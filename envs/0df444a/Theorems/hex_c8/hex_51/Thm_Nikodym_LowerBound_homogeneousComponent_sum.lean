-- Prove2me | Theorems.hex_c8.hex_51.Thm_Nikodym_LowerBound_homogeneousComponent_sum
-- name    : Nikodym.LowerBound.homogeneousComponent_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:59.361492+00:00
-- url     : https://prove2.me/theorems/c85169eb-e13a-4425-958b-06f62920b1a7
-- title:
--   Lower Bound: homogeneous Component sum
-- statement:
--   Blueprint A02/B01 (risk 3): homogeneous components of a finite sum.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L147-L150
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L147-L150

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}

theorem Nikodym.LowerBound.homogeneousComponent_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ K)
    (n : ℕ) :
    homogeneousComponent n (∑ i ∈ s, f i) = ∑ i ∈ s, homogeneousComponent n (f i) := by sorry
