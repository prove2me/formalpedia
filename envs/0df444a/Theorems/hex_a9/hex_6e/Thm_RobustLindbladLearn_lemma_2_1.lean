-- Prove2me | Theorems.hex_a9.hex_6e.Thm_RobustLindbladLearn_lemma_2_1
-- name    : RobustLindbladLearn.lemma_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:34:27.508364+00:00
-- url     : https://prove2.me/theorems/a96ed306-ceae-5955-a18b-bfc720934e5d
-- title:
--   Lemma 2.1 — unique Pauli–GKSL expansion (6) of a local-positive k-local generator; G_{P,Q}=0 off k-local pairs; O(n^k) nonzero coefficients
-- statement:
--   Lemma 2.1, arXiv:2606.23652v2, pp. 9–10. Fix k. There is C (depending only on k) such that for every n and every local-positive k-local decomposition (5): (existence) L = Σ_e L_e = −i[H, ·] + Σ_{P,Q ≠ I} G_{P,Q}(P · Q − ½{QP, ·}) with H = Σ_{P ≠ I} h_P P, h_P = Σ_e h_{e,P}, and G_{P,Q} = Σ_e Σ_a ℓ_{e,a,P} conj(ℓ_{e,a,Q}); (uniqueness) any two coefficient arrays (traceless H, arbitrary complex coefficients) that give the same superoperator in the form (6) agree on every nonidentity index; (locality) G_{P,Q} = 0 whenever |supp P ∪ supp Q| > k; (count) the number of nonzero G_{P,Q} and h_P is at most C n^k.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - generalization: uniqueness for (H, G) of the form (6) with traceless H → uniqueness for arbitrary complex coefficient arrays (h, G) (H need not be Hermitian, G need not be PSD); reason: the proof only uses that the maps P•Q form a basis and that H is traceless; specializes to the source
--   - encoding: "the number of nonzero coefficients is O(n^k)" → ∃ C (depending only on k) with count ≤ C n^k for every n and every decomposition; reason: the O-constant depends only on the fixed k
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Lemma 2.1, pp. 9–10

import Mathlib
import Definitions.hex_9b.hex_ec.Def_RobustLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 2.1, arXiv:2606.23652v2, pp. 9–10. Fix `k`. There is `C` (depending only on `k`) such
that for every `n` and every local-positive `k`-local decomposition (5):
(existence) `L = Σ_e L_e = −i[H, ·] + Σ_{P,Q ≠ I} G_{P,Q}(P · Q − ½{QP, ·})` with
`H = Σ_{P ≠ I} h_P P`, `h_P = Σ_e h_{e,P}`, and `G_{P,Q} = Σ_e Σ_a ℓ_{e,a,P} conj(ℓ_{e,a,Q})`;
(uniqueness) any two coefficient arrays (traceless `H`, arbitrary complex coefficients) that give
the same superoperator in the form (6) agree on every nonidentity index;
(locality) `G_{P,Q} = 0` whenever `|supp P ∪ supp Q| > k`;
(count) the number of nonzero `G_{P,Q}` and `h_P` is at most `C n^k`. -/
theorem lemma_2_1 (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (D : Decomp n),
      genK k D = genHG (hamCoeffs k D, kossak k D) ∧
      (∀ x x' : CoeffArray n, genHG x = genHG x' →
        (∀ P : Pauli n, P ≠ 0 → x.1 P = x'.1 P) ∧
        ∀ P Q : Pauli n, P ≠ 0 → Q ≠ 0 → x.2 P Q = x'.2 P Q) ∧
      (∀ P Q : Pauli n, k < (suppPair P Q).card → kossak k D P Q = 0) ∧
      (((Finset.univ.filter (fun P : Pauli n => P ≠ 0 ∧ hamCoeffs k D P ≠ 0)).card +
        (Finset.univ.filter (fun v : Pauli n × Pauli n =>
          v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ kossak k D v.1 v.2 ≠ 0)).card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ k := by sorry

end RobustLindbladLearn
