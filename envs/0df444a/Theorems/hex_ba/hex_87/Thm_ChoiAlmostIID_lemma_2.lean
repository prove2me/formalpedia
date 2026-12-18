-- Prove2me | Theorems.hex_ba.hex_87.Thm_ChoiAlmostIID_lemma_2
-- name    : ChoiAlmostIID.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:20.749929+00:00
-- url     : https://prove2.me/theorems/ba87b84e-6433-5e13-821e-fddaf2f18495
-- title:
--   Lemma 2 (orthonormal basis of the defect subspace), Eq. (17) — $|\mathcal T|=\sum_{j\le r}\binom nj(d_Ad_C-1)^j\le\binom nr(d_Ad_C)^r$
-- statement:
--   Let $V\in\mathcal L(A,C)$ be an isometry, $n\ge1$ and $0\le r\le n$. There is an orthonormal basis (for $\langle\cdot,\cdot\rangle_{\mathrm{nHS}}$) $\{K_t\}_{t\in\mathcal T}$ of $\operatorname{span}\mathcal K(A^n\to C^n,V^{\otimes(n-r)})$ such that $K_t\in\mathcal K(A^n\to C^n,V^{\otimes(n-r)})$ for all $t$ and
--   $$|\mathcal T|=\sum_{j=0}^r\binom nj(d_Ad_C-1)^j\le\binom nr(d_Ad_C)^r.$$
--   Three clauses: the basis lies in the generating set, the exact cardinality, the bound.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces A, C (Lemma 2 for every dimension) → C^a, C^c with nonempty finite index types; reason: the cardinality identity is false for d_A = 0 (span K = 0 while the sum is not 1); the proof uses <V,V>_nHS = d_A^{-1}Tr(1_A) = 1, which presupposes d_A >= 1 (Section 2 standing assumption)
--   - encoding: orthonormal basis {K_t}_{t in T} → a finite type T and a family K orthonormal for <.,.>_nHS whose span is span K; reason: definition of an orthonormal basis of a subspace
-- source:
--   arXiv:2610.00442v1, Lemma 2, p. 8

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Lemma 2, Eq. (17), p. 8 (orthonormal basis of the defect subspace): for an isometry
`V ∈ ℒ(A, C)`, `n ≥ 1` and `0 ≤ r ≤ n`, there is a `⟨·,·⟩_nHS`-orthonormal basis `{K_t}_{t ∈ 𝒯}` of
`span 𝒦(A^n → C^n, V^{⊗(n−r)})` with every `K_t ∈ 𝒦(A^n → C^n, V^{⊗(n−r)})` and
`|𝒯| = Σ_{j=0}^r C(n, j)(d_A d_C − 1)^j ≤ C(n, r)(d_A d_C)^r`. -/
theorem lemma_2 {a c : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype c] [DecidableEq c]
    [Nonempty c] (V : Matrix c a ℂ) (hV : IsIsometry V) (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (K : T → Matrix (Fin n → c) (Fin n → a) ℂ),
      IsNHSOrthonormalBasis K (Submodule.span ℂ (opDefectSet n (n - r) V)) ∧
      (∀ t, K t ∈ opDefectSet n (n - r) V) ∧
      Fintype.card T = ∑ j ∈ Finset.range (r + 1),
        n.choose j * (Fintype.card a * Fintype.card c - 1) ^ j ∧
      ∑ j ∈ Finset.range (r + 1), n.choose j * (Fintype.card a * Fintype.card c - 1) ^ j ≤
        n.choose r * (Fintype.card a * Fintype.card c) ^ r := by sorry

end ChoiAlmostIID
