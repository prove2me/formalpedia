-- Prove2me | Theorems.hex_72.hex_0f.Thm_CompanionTheory_RgFd_kNull_of
-- name    : CompanionTheory.RgFd.kNull_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:01:58.403021+00:00
-- url     : https://prove2.me/theorems/720f0ec8-a833-5bc8-a451-4b4011471f31
-- title:
--   Rg Fd: k Null of
-- statement:
--   The Rg Fd construction uses the k Null of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/FormalDegreeFormula/CKContinuous.lean#L44-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/FormalDegreeFormula/CKContinuous.lean#L44-L112

import Definitions.hex_fc.hex_83.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_3c.hex_6b.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CKContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}

theorem CompanionTheory.RgFd.kNull_of (hW : MomW) (hP : CoefPow) : KNull := by sorry
