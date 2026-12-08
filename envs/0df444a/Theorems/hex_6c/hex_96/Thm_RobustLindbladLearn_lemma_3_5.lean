-- Prove2me | Theorems.hex_6c.hex_96.Thm_RobustLindbladLearn_lemma_3_5
-- name    : RobustLindbladLearn.lemma_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:41.927995+00:00
-- url     : https://prove2.me/theorems/6c96d8ed-f325-5d0b-b2d3-f7be9ffd8818
-- title:
--   Lemma 3.5 — Algorithm 1 recovers all coefficients in I°_k with entrywise error O_k(n^{k−1})ε_L in O(n^k) operations
-- statement:
--   Lemma 3.5 (Correctness, efficiency, and stability of the local χ-recovery), arXiv:2606.23652v2, p. 16. Fix k ≥ 1. There is C (depending only on k) such that for every n, every generator L with a local-positive k-local decomposition (5), every ε_L and every family of estimates with |L̂_{A⊗I, B⊗I} − L_{A⊗I, B⊗I}| ≤ ε_L for all regions |R| ≤ k and A, B ∈ P_R, the output of Algorithm 1 satisfies max_{(P,Q) ∈ I°_k} |χ̂_{P,Q} − χ_{P,Q}| ≤ C n^{k−1} ε_L (in particular it recovers every nonidentity coefficient exactly from exact inputs; χ_{I,I} is excluded), and Algorithm 1 is a straight-line real-RAM program of at most C n^k operations (declared unit-cost model).
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: O_k(n^{k−1})ε_L, O(n^k) elementary operations → one constant C (depending only on k): error ≤ C n^{k−1} ε_L, program length ≤ C n^k; reason: O-constants depend only on k
--   - encoding: O_k(n^k) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - encoding: Algorithm 1 (pseudo-code) → alg1: the descending recursion descRec with fuel k on the local Fierz marginals localChi; reason: every extension has strictly larger support, so fuel k computes the recursion exactly; same output
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Lemma 3.5, p. 16

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 3.5 (Correctness, efficiency, and stability of the local χ-recovery),
arXiv:2606.23652v2, p. 16. Fix `k ≥ 1`. There is `C` (depending only on `k`) such that for every
`n`, every generator `L` with a local-positive `k`-local decomposition (5), every `ε_L` and every
family of estimates with `|L̂_{A⊗I, B⊗I} − L_{A⊗I, B⊗I}| ≤ ε_L` for all regions `|R| ≤ k` and
`A, B ∈ P_R`, the output of Algorithm 1 satisfies `max_{(P,Q) ∈ I°_k} |χ̂_{P,Q} − χ_{P,Q}| ≤
C n^{k−1} ε_L` (in particular it recovers every nonidentity coefficient exactly from exact
inputs; `χ_{I,I}` is excluded), and Algorithm 1 is a straight-line real-RAM program of at most
`C n^k` operations (declared unit-cost model). -/
theorem lemma_3_5 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ),
      (∀ (D : Decomp n) (εL : ℝ) (Lh : Arr n), PTMAcc k εL (genK k D) Lh →
        ∀ v ∈ Iok n k, ‖alg1 k Lh v.1 v.2 - chi (genK k D) v.1 v.2‖ ≤
          C * (n : ℝ) ^ (k - 1) * εL) ∧
      SLPComputes (fun _ : Arr n => True) (encPTM k) decArr (ArrAgree k) (alg1 k)
        (C * (n : ℝ) ^ k) := by sorry

end RobustLindbladLearn
