-- Prove2me | Theorems.hex_b9.hex_86.Thm_GlobalTheory_T_graded_second_isometric_O1
-- name    : GlobalTheory.T.graded_second_isometric_O1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:12:42.262486+00:00
-- url     : https://prove2.me/theorems/b98648be-e832-516c-9dd7-59948ecee4eb
-- title:
--   T: graded second isometric O1
-- statement:
--   The T construction uses the graded second isometric O1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSecondIsometricO1Statement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSecondIsometricO1Statement.lean#L10-L11

import Mathlib
import Definitions.hex_f2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1
import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_26.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.graded_second_isometric_O1 : (VMetric.grLB TautFlag.flag 1 TautFlag.stdH.cInf).Isometric (ProjSpace.hermitianTwistingSheaf ℤ 1) := by sorry
