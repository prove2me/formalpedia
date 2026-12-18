-- Prove2me | Theorems.hex_5c.hex_93.Thm_RobustLindbladLearn_lemma_4_1
-- name    : RobustLindbladLearn.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:34:52.674431+00:00
-- url     : https://prove2.me/theorems/5c937c87-4219-50bc-b471-31666cad4e01
-- title:
--   Lemma 4.1 — coefficient-strength bridge: adjoint norms of K^H_P, K^G_{P,Q} and ‖(2h,G)‖_{loc,1} ≤ (16^k−1)α
-- statement:
--   Lemma 4.1 (Coefficient-strength bridge), arXiv:2606.23652v2, p. 27. (i) Let x = (h, G) be a coefficient array whose nonzero coefficients are each supported on at most k sites, with ‖x‖_{loc,1} ≤ g. The elementary maps K^H_P = −i h_P [P, ·] and K^G_{P,Q} = G_{P,Q}(P · Q − ½{QP, ·}) (P, Q ≠ I) are supported on their coefficient supports, their adjoints annihilate the identity, ‖(K^H_P)†‖_{2→2} ≤ 2|h_P|, ‖(K^G_{P,Q})†‖_{2→2} ≤ 2|G_{P,Q}|, and for every site u the sum of these adjoint norms over terms whose support contains u is at most 2‖(h, G)‖_{loc,1} ≤ 2g. (ii) If L admits a local-positive k-local decomposition (5), then ‖(2h, G)‖_{loc,1} ≤ c_k α, c_k = 16^k − 1, with α its weighted interaction strength (30).
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - generalization: x = (h, G) the coefficients of a Lindblad generator (real h, PSD G) with nonzero coefficients on ≤ k sites → any complex coefficient array with nonzero coefficients on ≤ k sites; reason: the norm and support bounds use no realness or positivity; specializes to the source
--   - encoding: maps "supported on their coefficient supports" → SupOpOn S K: every χ-coefficient of K vanishes unless supp P ∪ supp Q ⊆ S; reason: a superoperator acting trivially outside S has exactly this χ-expansion
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Lemma 4.1, p. 27

import Mathlib
import Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 4.1 (Coefficient-strength bridge), arXiv:2606.23652v2, p. 27.
(i) Let `x = (h, G)` be a coefficient array whose nonzero coefficients are each supported on at
most `k` sites, with `‖x‖_{loc,1} ≤ g`. The elementary maps `K^H_P = −i h_P [P, ·]` and
`K^G_{P,Q} = G_{P,Q}(P · Q − ½{QP, ·})` (`P, Q ≠ I`) are supported on their coefficient supports,
their adjoints annihilate the identity, `‖(K^H_P)†‖_{2→2} ≤ 2|h_P|`,
`‖(K^G_{P,Q})†‖_{2→2} ≤ 2|G_{P,Q}|`, and for every site `u` the sum of these adjoint norms over
terms whose support contains `u` is at most `2‖(h, G)‖_{loc,1} ≤ 2g`.
(ii) If `L` admits a local-positive `k`-local decomposition (5), then
`‖(2h, G)‖_{loc,1} ≤ c_k α`, `c_k = 16^k − 1`, with `α` its weighted interaction strength (30). -/
theorem lemma_4_1 (n k : ℕ) :
    (∀ (x : CoeffArray n) (g : ℝ),
      (∀ P : Pauli n, P ≠ 0 → x.1 P ≠ 0 → weight P ≤ k) →
      (∀ P Q : Pauli n, P ≠ 0 → Q ≠ 0 → x.2 P Q ≠ 0 → (suppPair P Q).card ≤ k) →
      locNorm k x ≤ g →
      (∀ P : Pauli n, P ≠ 0 →
        SupOpOn (support P) (hamSuper (x.1 P • pm P)) ∧
        app (adjHS (hamSuper (x.1 P • pm P))) 1 = 0 ∧
        norm22 (adjHS (hamSuper (x.1 P • pm P))) ≤ 2 * ‖x.1 P‖) ∧
      (∀ P Q : Pauli n, P ≠ 0 → Q ≠ 0 →
        SupOpOn (suppPair P Q) (x.2 P Q • dissBasis P Q) ∧
        app (adjHS (x.2 P Q • dissBasis P Q)) 1 = 0 ∧
        norm22 (adjHS (x.2 P Q • dissBasis P Q)) ≤ 2 * ‖x.2 P Q‖) ∧
      ∀ u : Fin n,
        (∑ P ∈ (hIdx n k).filter (fun P => u ∈ support P),
            norm22 (adjHS (hamSuper (x.1 P • pm P))) +
          ∑ v ∈ (GIdx n k).filter (fun v => u ∈ suppPair v.1 v.2),
            norm22 (adjHS (x.2 v.1 v.2 • dissBasis v.1 v.2))) ≤ 2 * locNorm k x ∧
        2 * locNorm k x ≤ 2 * g) ∧
    ∀ D : Decomp n, locNorm k (dblH (coeffs (genK k D))) ≤ (16 ^ k - 1) * alphaD k D := by sorry

end RobustLindbladLearn
