-- Prove2me | Theorems.hex_ae.hex_01.Thm_GlobalTheory_FGDepth_isExp_expOf
-- name    : GlobalTheory.FGDepth.isExp_expOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:44:41.954392+00:00
-- url     : https://prove2.me/theorems/ae01bebb-e22d-4ec0-8c5b-758329fbb3f4
-- title:
--   FGDepth: is Exp exp Of
-- statement:
--   The FGDepth construction uses the is Exp exp Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsExpEqOfSubstLg.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsExpEqOfSubstLg.lean#L22-L24

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EqZeroOrSingleOfDegreeLtTwo
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh
open GlobalTheory GlobalTheory.FGDepth
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}

theorem GlobalTheory.FGDepth.isExp_expOf {d : ℕ} (G : LogFGL v d) : IsExp G (expOf G) := by sorry
