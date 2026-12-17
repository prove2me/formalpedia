-- Prove2me | Theorems.hex_85.hex_8e.Thm_FermiLeeYang_eq_3
-- name    : FermiLeeYang.eq_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:20.239122+00:00
-- url     : https://prove2.me/theorems/858e0d10-f6df-5f35-9817-4df12342d1db
-- title:
--   Eq. (3) — the two (2c) terms $(q^+,q^-)$, $(q^-,q^+)$ add up to $-2U(q^+q^-+q^-q^+)=-4U(n(v)-\frac12)(n(w)-\frac12)-U$; attractive interactions (4) are in the class
-- statement:
--   (i) For every orthonormal pair $(v,w)$ and every real $U$, the interaction (2c) with the two terms $(r_1,s_1)=(q^+_{v,w},q^-_{v,w})$, $(r_2,s_2)=(q^-_{v,w},q^+_{v,w})$ and couplings $U_1=U_2=U$ equals $-2U(q^+_{v,w}q^-_{v,w}+q^-_{v,w}q^+_{v,w})$, and this equals $-4U(n(v)-\tfrac12)(n(w)-\tfrac12)-U$. (ii) For all real $U_{ij}$ there are finitely many terms with couplings $U'_k\ge0$ and $r_k,s_k\in\mathcal Q$, and a real $c$, with $-\sum_{i<j}|U_{ij}|(n_i-\tfrac12)(n_j-\tfrac12)=-\sum_kU'_k(r_ks_k+s_k^\dagger r_k^\dagger)+c\,I$ (Eq. (4)).
--
--   Differences from the source:
--   - generalization: couplings U_k ≥ 0 in the identity (3) → every real U; reason: the identity is algebraic in U; the paper's U_k ≥ 0 is an instance
--   - reading: 'the above class also contains attractive interactions (4)' → (4) equals an interaction of the form (2c) with nonnegative couplings plus a real multiple of the identity; reason: Eq. (3) itself produces the constant −U_k; constants do not affect any statement of the class
--   - encoding: modes i < j → basis vectors e_i, e_j of ℂ^N with i < j in the order of Fin N; reason: the paper's mode labels
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Eq. (3) (attractive density-density interactions in the class), p. 2

import Definitions.hex_6a.hex_34.Def_FermiLeeYang_LYHam
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Eq. (3)** (with Eq. (4)). (i) For every orthonormal pair `(v, w)` and coupling `U`, the two terms of
Eq. (2c) with `(r, s) = (q⁺_{v,w}, q⁻_{v,w})` and `(q⁻_{v,w}, q⁺_{v,w})` and equal couplings `U` add up
to `−2U(q⁺q⁻ + q⁻q⁺) = −4U(n(v) − ½)(n(w) − ½) − U`. (ii) Hence for all real `U_ij` the attractive
interaction `−Σ_{i<j} |U_ij|(n_i − ½)(n_j − ½)` of Eq. (4) is an interaction of the form (2c) with
nonnegative couplings plus a real multiple of the identity (arXiv:2609.23942v2, Eqs. (3)–(4), p. 2). -/
theorem eq_3 {N : ℕ} (v w : Fin N → ℂ) (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1)
    (hvw : star v ⬝ᵥ w = 0) (U : ℝ) :
    (Vint ![U, U] ![⟨true, v, w, hv, hw, hvw⟩, ⟨false, v, w, hv, hw, hvw⟩]
        ![⟨false, v, w, hv, hw, hvw⟩, ⟨true, v, w, hv, hw, hvw⟩] =
      (-2 * (U : ℂ)) • (qop 1 v w * qop (-1) v w + qop (-1) v w * qop 1 v w)) ∧
    ((-2 * (U : ℂ)) • (qop 1 v w * qop (-1) v w + qop (-1) v w * qop 1 v w) =
      (-4 * (U : ℂ)) • ((numV v - (1 / 2 : ℂ) • 1) * (numV w - (1 / 2 : ℂ) • 1)) - (U : ℂ) • 1) ∧
    (∀ Uij : Fin N → Fin N → ℝ, ∃ (K : ℕ) (U' : Fin K → ℝ) (r s : Fin K → QOp N) (c : ℝ),
      (∀ k, 0 ≤ U' k) ∧
      -(∑ i, ∑ j, if i < j then
          ((|Uij i j| : ℝ) : ℂ) • ((num N i - (1 / 2 : ℂ) • 1) * (num N j - (1 / 2 : ℂ) • 1))
        else 0) = Vint U' r s + (c : ℂ) • 1) := by sorry

end FermiLeeYang
