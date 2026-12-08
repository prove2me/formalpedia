-- Prove2me | Theorems.hex_d9.hex_2a.Thm_Prove2MeRevisedTanZhou_complete_dimension
-- name    : Prove2MeRevisedTanZhou.complete_dimension
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:37:50.007232+00:00
-- url     : https://prove2.me/theorems/d92a17c7-f79b-53dc-ab75-14936c1e2952
-- title:
--   Exact dimension for every allowed monotone approximation function
-- statement:
--   For each positive nonincreasing ψ≤1, the points in (0,1] lying within strict distance ψ(Q)/Q of infinitely many of their standard Lüroth convergents have Hausdorff dimension 1/(1+τ), where τ is the lower limit of −log ψ(q)/log q. Infinite τ gives dimension zero. [Original source](https://math.colgate.edu/~integers/aa45/aa45.pdf#page=7) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/revised-tan-zhou-luroth/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/revised-tan-zhou-luroth/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/revised-tan-zhou-luroth/FORMALIZATION.md)
-- source:
--   Ying Wai Lee, INTEGERS 26 (2026), A45, Conjecture 2, revised Tan and Zhou conjecture, https://math.colgate.edu/~integers/aa45/aa45.pdf#page=7

import Definitions.hex_e7.hex_f4.Def_Prove2MeRevisedTanZhou

open Prove2MeRevisedTanZhou

open scoped BigOperators

theorem Prove2MeRevisedTanZhou.complete_dimension (ψ : ℕ → ℝ) (_hψ : ∀ q, ψ q ∈ Set.Ioc (0:ℝ) 1) (_hmono : Antitone ψ) :
    dimH (approximatedSet ψ) = (1+lowerOrder ψ)⁻¹ := by sorry
