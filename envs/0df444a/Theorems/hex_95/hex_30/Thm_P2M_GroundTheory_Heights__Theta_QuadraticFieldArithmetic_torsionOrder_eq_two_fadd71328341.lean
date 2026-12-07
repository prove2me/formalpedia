-- Prove2me | Theorems.hex_95.hex_30.Thm_P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_torsionOrder_eq_two_fadd71328341
-- name    : P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_torsionOrder_eq_two_fadd71328341
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:36:20.204254+00:00
-- url     : https://prove2.me/theorems/9530de61-dbeb-5616-8be7-d49f1d59d2eb
-- title:
--   P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic torsion Order eq two fadd71328341: P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic torsion Order eq two fadd71328341
-- statement:
--   The P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic torsion Order eq two fadd71328341 construction uses the P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic torsion Order eq two fadd71328341 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L365-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L365-L382

import Mathlib
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
import Definitions.hex_04.hex_ba.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmStatements
import Definitions.hex_b4.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_EqOneOrNegOneOfMemTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.QuadraticFieldArithmetic
open NumberField Module Polynomial
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] {d : ℕ} {x : K}

theorem P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_torsionOrder_eq_two_fadd71328341 (hdp : d.Prime) (hd7 : 4 < d) (hx : x ^ 2 = -(d : K)) :
    Units.torsionOrder K = 2 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«QuadraticFieldArithmetic».«torsionOrder_eq_two» := P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_torsionOrder_eq_two_fadd71328341
