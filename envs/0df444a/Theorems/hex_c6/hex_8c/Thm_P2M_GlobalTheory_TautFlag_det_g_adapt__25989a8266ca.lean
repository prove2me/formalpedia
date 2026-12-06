-- Prove2me | Theorems.hex_c6.hex_8c.Thm_P2M_GlobalTheory_TautFlag_det_g_adapt__25989a8266ca
-- name    : P2M_GlobalTheory_TautFlag_det_g_adapt__25989a8266ca
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:10:52.521479+00:00
-- url     : https://prove2.me/theorems/c68c2628-fb9c-597f-a6fc-ea0b212a5dad
-- title:
--   P2 M Global Theory Taut Flag det g adapt  25989a8266ca: P2 M Global Theory Taut Flag det g adapt  25989a8266ca
-- statement:
--   The P2 M Global Theory Taut Flag det g adapt  25989a8266ca construction uses the P2 M Global Theory Taut Flag det g adapt  25989a8266ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedFirstIsometricDualO1.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedFirstIsometricDualO1.lean#L31-L37

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_b3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedFirstIsometricDualO1
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ProjSpace GlobalTheory.QCoh
open GlobalTheory GlobalTheory.TautFlag

theorem P2M_GlobalTheory_TautFlag_det_g_adapt__25989a8266ca (j j' : Fin 2) :
    (VB.det (flag.gr 0) 1).g (adapt₀ j).quot (adapt₀ j').quot = ((O1 ℤ 1).g j j')⁻¹ := by sorry

alias «GlobalTheory».«TautFlag».«det_g_adapt₀» := P2M_GlobalTheory_TautFlag_det_g_adapt__25989a8266ca
