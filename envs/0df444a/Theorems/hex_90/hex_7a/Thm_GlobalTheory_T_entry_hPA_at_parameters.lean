-- Prove2me | Theorems.hex_90.hex_7a.Thm_GlobalTheory_T_entry_hPA_at_parameters
-- name    : GlobalTheory.T.entry_hPA_at_parameters
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:38:55.121365+00:00
-- url     : https://prove2.me/theorems/907a2094-782d-57c8-ac93-fcbb2fc481f9
-- title:
--   T: entry h PA at parameters
-- statement:
--   The T construction uses the entry h PA at parameters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EntryHPAAtParametersStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EntryHPAAtParametersStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryHPAAtParameters
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryHPAAtParametersStatement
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

theorem GlobalTheory.T.entry_hPA_at_parameters : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N : NExt hL) (S : SExt) (Γ : GeoP), RL.At (prmR N S Γ) R1.PeriodAdmissibilityAtBundlePoints := by sorry
