-- Prove2me | Theorems.hex_5c.hex_85.Thm_GlobalTheory_TautFlag_resM_s_eq_ratioOn_smul
-- name    : GlobalTheory.TautFlag.resM_s_eq_ratioOn_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:10:51.492118+00:00
-- url     : https://prove2.me/theorems/5c854b63-3d34-5d29-8808-2464bf204c83
-- title:
--   Taut Flag: res M s eq ratio On smul
-- statement:
--   The Taut Flag construction uses the res M s eq ratio On smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedFirstIsometricDualO1.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedFirstIsometricDualO1.lean#L16-L22

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_b3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedFirstIsometricDualO1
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

theorem GlobalTheory.TautFlag.resM_s_eq_ratioOn_smul (j j' : Fin 2) {V : (PSpace ℤ 1).Opens} (h : V ≤ chart ℤ 1 j) (h' : V ≤ chart ℤ 1 j') :
    resM K h' (s j') = ratioOn V j' h' j • resM K h (s j) := by sorry
