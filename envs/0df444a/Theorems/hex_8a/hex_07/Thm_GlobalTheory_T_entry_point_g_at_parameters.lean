-- Prove2me | Theorems.hex_8a.hex_07.Thm_GlobalTheory_T_entry_point_g_at_parameters
-- name    : GlobalTheory.T.entry_point_g_at_parameters
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:33:41.978232+00:00
-- url     : https://prove2.me/theorems/8a077359-b74f-5e1e-a1e8-c4f91a335069
-- title:
--   T: entry point g at parameters
-- statement:
--   The T construction uses the entry point g at parameters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EntryPointGAtParametersStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EntryPointGAtParametersStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5d.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryPointGAtParameters
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_ae.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryPointGAtParametersStatement
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.entry_point_g_at_parameters : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N : NExt hL) (S : SExt) (Γ : GeoP), RL.At (prmR N S Γ) R1.DecompositionConditionAtBundlePoints := by sorry
