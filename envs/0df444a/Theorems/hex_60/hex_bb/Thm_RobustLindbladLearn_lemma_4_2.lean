-- Prove2me | Theorems.hex_60.hex_bb.Thm_RobustLindbladLearn_lemma_4_2
-- name    : RobustLindbladLearn.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:35:58.878364+00:00
-- url     : https://prove2.me/theorems/60bbe50d-0591-5ff4-9d4e-617cbe47c572
-- title:
--   Lemma 4.2 — degree-(κ + ⌈log₂(1/ε)⌉) Taylor polynomial approximates e^{tL†}[Q] to ε‖Q‖₂ for t ≤ (4αk)^{−1}
-- statement:
--   Lemma 4.2 (Polynomial Approximations to Heisenberg Evolution), arXiv:2606.23652v2, p. 28. In the setting of Lemma 4.3 (local summands supported on their regions, adjoints annihilating the identity, weighted strength α), for q ≥ 1, an operator Q supported on at most q sites, κ = ⌈q/k⌉, every ε ∈ (0, 1) and every t ∈ [0, (4αk)^{−1}] (all t ≥ 0 when α = 0), the Taylor polynomial Q^{(d)}(t) = Σ_{m=0}^d (t^m/m!)(L†)^m(Q) of degree d = κ + ⌈log₂(1/ε)⌉ satisfies (33) ‖e^{tL†}(Q) − Q^{(d)}(t)‖₂ ≤ ε‖Q‖₂.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - generalization: L with a local-positive k-local decomposition → any sum L = Σ_{|e|≤k} L_e of superoperators supported on e whose adjoints annihilate the identity; reason: as in Lemma 4.3; specializes to local-positive decompositions
--   - encoding: e^{tL†} → evolution (adjHS L) t = exp(t L†); reason: same operator
--   - encoding: t ∈ [0, (4αk)^{−1}] → 0 ≤ t and t·(4αk) ≤ 1; reason: the same interval for α > 0; for α = 0 the source interval is [0, ∞), which the product form keeps (Lean's 0⁻¹ = 0 would have pinned t = 0)
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Lemma 4.2, p. 28

import Mathlib
import Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 4.2 (Polynomial Approximations to Heisenberg Evolution), arXiv:2606.23652v2, p. 28. In
the setting of Lemma 4.3 (local summands supported on their regions, adjoints annihilating the
identity, weighted strength `α`), for `q ≥ 1`, an operator `Q` supported on at most `q` sites,
`κ = ⌈q/k⌉`, every `ε ∈ (0, 1)` and every `t ∈ [0, (4αk)^{−1}]` (`t·4αk ≤ 1`, all `t ≥ 0` when `α = 0`), the Taylor polynomial
`Q^{(d)}(t) = Σ_{m=0}^d (t^m/m!)(L†)^m(Q)` of degree `d = κ + ⌈log₂(1/ε)⌉` satisfies (33)
`‖e^{tL†}(Q) − Q^{(d)}(t)‖₂ ≤ ε‖Q‖₂`. -/
theorem lemma_4_2 (n k : ℕ) (hk : 1 ≤ k) (K : Finset (Fin n) → SOp n)
    (hK : ∀ e ∈ regions n k, SupOpOn e (K e) ∧ app (adjHS (K e)) 1 = 0)
    (q : ℕ) (hq : 1 ≤ q) (A : Finset (Fin n)) (hA : A.card ≤ q) (Q : MOp n) (hQ : SuppOn A Q)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t * (4 * (⨆ u : Fin n, ∑ e ∈ (regions n k).filter (fun e => u ∈ e),
      norm22 (adjHS (K e))) * k) ≤ 1) :
    hsNorm (app (evolution (adjHS (∑ e ∈ regions n k, K e)) t) Q -
      ∑ m ∈ Finset.range ((q + k - 1) / k + ⌈Real.logb 2 (1 / ε)⌉₊ + 1),
        ((t ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) •
          app ((adjHS (∑ e ∈ regions n k, K e)) ^ m) Q) ≤ ε * hsNorm Q := by sorry

end RobustLindbladLearn
