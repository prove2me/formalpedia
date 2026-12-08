-- Prove2me | Theorems.hex_bb.hex_c9.Thm_RobustLindbladLearn_corollary_3_6
-- name    : RobustLindbladLearn.corollary_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:19.357461+00:00
-- url     : https://prove2.me/theorems/bbc9ec4b-7323-59c1-93b4-25209ba489cb
-- title:
--   Corollary 3.6 — efficiently computable Ĝ, ĥ with entrywise error O_k(n^{k−1})ε_L in O_k(n^k) operations
-- statement:
--   Corollary 3.6, arXiv:2606.23652v2, p. 17. Fix k ≥ 1. There is C (depending only on k) such that for every n there are estimators (ĥ, Ĝ) of the local PTM estimates, computed by a straight-line real-RAM program of at most C n^k operations, with |Ĝ_{P,Q} − G_{P,Q}| ≤ C n^{k−1} ε_L for all P, Q ≠ I with |supp P ∪ supp Q| ≤ k and |ĥ_P − h_P| ≤ C n^{k−1} ε_L for all P ∈ P_{n,≤k} ∖ {I}, under the hypotheses of Lemma 3.5.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: O_k(n^k) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - encoding: O_k(n^{k−1})ε_L → C n^{k−1} ε_L with C depending only on k; reason: O-constant depends only on k
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Corollary 3.6, p. 17

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 3.6, arXiv:2606.23652v2, p. 17. Fix `k ≥ 1`. There is `C` (depending only on `k`)
such that for every `n` there are estimators `(ĥ, Ĝ)` of the local PTM estimates, computed by a
straight-line real-RAM program of at most `C n^k` operations, with
`|Ĝ_{P,Q} − G_{P,Q}| ≤ C n^{k−1} ε_L` for all `P, Q ≠ I` with `|supp P ∪ supp Q| ≤ k` and
`|ĥ_P − h_P| ≤ C n^{k−1} ε_L` for all `P ∈ P_{n,≤k} ∖ {I}`, under the hypotheses of Lemma 3.5. -/
theorem corollary_3_6 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), ∃ est : Arr n → CoeffArray n,
      (∀ (D : Decomp n) (εL : ℝ) (Lh : Arr n), PTMAcc k εL (genK k D) Lh →
        CoeffClose k (C * (n : ℝ) ^ (k - 1) * εL) (est Lh) (coeffs (genK k D))) ∧
      SLPComputes (fun _ : Arr n => True) (encPTM k) decCoeff (CoeffAgree k) est
        (C * (n : ℝ) ^ k) := by sorry

end RobustLindbladLearn
