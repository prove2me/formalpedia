-- Prove2me | Theorems.hex_be.hex_a8.Thm_P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_trace_eq_of_491336e294df
-- name    : P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_trace_eq_of_491336e294df
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:36:15.672985+00:00
-- url     : https://prove2.me/theorems/bea8026f-3d64-5a33-a690-4a0e2c42a301
-- title:
--   P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic trace eq of 491336e294df: P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic trace eq of 491336e294df
-- statement:
--   The P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic trace eq of 491336e294df construction uses the P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic trace eq of 491336e294df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L269-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L269-L271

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

theorem P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_trace_eq_of_491336e294df (y : K) (q : ℚ) (h : y + GroundTheory.Global.Quadratic.conj K y = algebraMap ℚ K q) :
    Algebra.trace ℚ K y = q := by sorry

alias «GroundTheory».«Heights₂».«Theta».«QuadraticFieldArithmetic».«trace_eq_of» := P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_trace_eq_of_491336e294df
