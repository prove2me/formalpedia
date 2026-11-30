-- Prove2me | Theorems.hex_78.hex_ea.Thm_Nikodym_LowerBound_homogenizeTo_mem_homogenization_iff
-- name    : Nikodym.LowerBound.homogenizeTo_mem_homogenization_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:39:03.72107+00:00
-- url     : https://prove2.me/theorems/78ea0dfe-0e4b-4a4e-b4d1-792ba3d58d74
-- title:
--   Lower Bound: homogenize To mem homogenization iff
-- statement:
--   Blueprint A05: for `deg F ≤ t`, `homogenizeTo t F ∈ Iʰ` iff `F ∈ I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L267-L270
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L267-L270

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}

theorem Nikodym.LowerBound.homogenizeTo_mem_homogenization_iff {t : ℕ} {F : MvPolynomial (Fin d) K}
    (hF : F.totalDegree ≤ t) (I : Ideal (MvPolynomial (Fin d) K)) :
    homogenizeTo t F ∈ homogenization I ↔ F ∈ I := by sorry
