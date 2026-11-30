-- Prove2me | Theorems.hex_5a.hex_d3.Thm_Nikodym_LowerBound_exists_hilbert_bounds
-- name    : Nikodym.LowerBound.exists_hilbert_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:40:29.718751+00:00
-- url     : https://prove2.me/theorems/5ad3bad5-2fc5-59ab-84cb-fbe8d8fce1c3
-- title:
--   Lower Bound: exists hilbert bounds
-- statement:
--   Node A08-core: **uniform Hilbert bounds for a prime ideal.** For a prime `I ⊆ K[X₁, …, X_d]`
--   with `k := quotDim I` there are `Δ > 0` (the generic rank of `(Q ⧸ Iʰ)` over a linear Noether
--   normalization `S = K[Y₀, …, Y_k]`) and degrees `e : Fin Δ → ℕ` with
--   `∑_{i : e i ≤ t} (t - e i + k).choose k ≤ hilbert I t ≤ Δ * (t + k).choose k` for every `t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L607-L634
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L607-L634

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
attribute [local instance] FractionRing.liftAlgebra fracModule
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

theorem Nikodym.LowerBound.exists_hilbert_bounds [Infinite K] (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime] :
    ∃ (Δ : ℕ) (e : Fin Δ → ℕ), 0 < Δ ∧
      (∀ t, ∑ i ∈ Finset.univ.filter (fun i ↦ e i ≤ t),
        (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t) ∧
      (∀ t, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) := by sorry
