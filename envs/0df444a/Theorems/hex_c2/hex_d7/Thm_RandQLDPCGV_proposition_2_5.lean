-- Prove2me | Theorems.hex_c2.hex_d7.Thm_RandQLDPCGV_proposition_2_5
-- name    : RandQLDPCGV.proposition_2_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:51.513745+00:00
-- url     : https://prove2.me/theorems/c2d79e79-095c-51a3-a335-718739a8cee9
-- title:
--   Proposition 2.5 — symplectic dual, parameters and distance of a concatenated code
-- statement:
--   Let $L_{\rm out}\le\mathbb F_p^{2mn}$ define an $[[n,k]]_{p^m}$ stabilizer code, and for each $i\in[n]$ let $(L_i,\varphi_i)$ be an inner encoding: $L_i\le\mathbb F_p^{2n_{\rm inn}}$ an $[[n_{\rm inn},m]]_p$ code, $L_i^{\perp_{\rm sym}}=L_i\oplus W_i$, and $\varphi_i:\mathbb F_p^{2m}\to W_i$ a symplectic isomorphism. Let $L_{\rm con}=L_{\rm inn}\oplus\Phi(L_{\rm out})$. Then $L_{\rm con}$ is isotropic,
--   $$L_{\rm con}^{\perp_{\rm sym}}=L_{\rm inn}\oplus\Phi\big(L_{\rm out}^{\perp_{\rm sym}}\big),$$
--   $L_{\rm con}$ is an $[[nn_{\rm inn},mk,d]]_p$ code, and its ($p$-ary) distance is
--   $$d=\min_{y\in L_{\rm out}^{\perp_{\rm sym}}\setminus L_{\rm out}}\|\Phi(y)\|_{L_{\rm inn}}=\min_{y\in L_{\rm out}^{\perp_{\rm sym}}\setminus L_{\rm out}}\sum_{i=1}^n\|\varphi_i(y_i)\|_{L_i}.$$
--
--   This identifies the logical operators of a concatenated code, and is the starting point of every distance estimate in the paper.
--
--   **Formalization Note** The dimension statement is written $\dim L_{\rm con}+mk=nn_{\rm inn}$; minima are taken in $\mathbb N\cup\{\infty\}$.
--
--   Differences from the source:
--   - encoding: W_i with L_i^⊥ = L_i ⊕ W_i and a symplectic isomorphism φ_i : F_p^{2m} → W_i → φ_i symplectic linear with image in L_i^⊥ meeting L_i only in 0 (IsInnerEncoding); reason: the image of such φ_i is exactly such a complement W_i, and every (W_i, φ_i) arises this way
--   - reading: ∥φ(y_i)∥_{L_i} in the last expression → ∥φ_i(y_i)∥_{L_i}; reason: the encoding of block i is φ_i (Definition 2.4); φ is a typo
--   - encoding: distance d (a minimum, undefined when L^⊥ = L) → d ∈ ℕ∞ with d = ∞ when L^⊥ = L; "distance at least x" as: every v ∈ L^⊥ \ L has weight ≥ x; reason: Lean convention; same instances
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Proposition 2.5, p. 9 (PDF 11)

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

namespace RandQLDPCGV

/-- Proposition 2.5 (arXiv:2610.02648v1, p. 9): the concatenated subspace is isotropic,
`L_con^{⊥sym} = L_inn ⊕ Φ(L_out^{⊥sym})`, it is an `[[n n_inn, mk]]_p` code, and its (`p`-ary)
distance is `min_{y ∈ L_out^{⊥sym} \ L_out} ‖Φ(y)‖_{L_inn} = min_y ∑_i ‖φ_i(y_i)‖_{L_i}`. -/
theorem proposition_2_5 {p : ℕ} [Fact p.Prime] {n m ninn k : ℕ}
    (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m))) (hLout : IsStabCode Lout k)
    (L : Fin n → Submodule (ZMod p) (QV p (Fin ninn)))
    (φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn)))
    (hφ : ∀ i, IsInnerEncoding (L i) (φ i)) :
    IsIsotropic (concat Lout L φ) ∧
    sympPerp (concat Lout L φ) = innerSum L ⊔ (sympPerp Lout).map (PhiMap φ) ∧
    Module.finrank (ZMod p) (concat Lout L φ) + m * k = n * ninn ∧
    codeDist wt (concat Lout L φ) =
      ⨅ y ∈ logicals Lout, ((cosetWt wt (innerSum L) (PhiMap φ y) : ℕ) : ℕ∞) ∧
    (⨅ y ∈ logicals Lout, ((cosetWt wt (innerSum L) (PhiMap φ y) : ℕ) : ℕ∞)) =
      ⨅ y ∈ logicals Lout, ((∑ i, cosetWt wt (L i) (φ i (block y i)) : ℕ) : ℕ∞) := by sorry

end RandQLDPCGV
