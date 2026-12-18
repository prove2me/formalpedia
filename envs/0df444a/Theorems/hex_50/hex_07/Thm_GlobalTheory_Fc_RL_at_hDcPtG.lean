-- Prove2me | Theorems.hex_50.hex_07.Thm_GlobalTheory_Fc_RL_at_hDcPtG
-- name    : GlobalTheory.Fc.RL.at_hDcPtG
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:38:20.742006+00:00
-- url     : https://prove2.me/theorems/500791c0-e082-5050-84a6-ed6f5760f7dc
-- title:
--   RL: at h Dc Pt G
-- statement:
--   The RL construction uses the at h Dc Pt G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EntryPointGAtParameters.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EntryPointGAtParameters.lean#L22-L25

import Mathlib
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_24.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowConditionsAtCompanionFromReadings
import Definitions.hex_5d.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryPointGAtParameters
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.RL

theorem GlobalTheory.Fc.RL.at_hDcPtG : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N : NExt hL) (S : SExt) (Γ : GeoP),
    RL.At (prmR N S Γ) R1.DecompositionConditionAtBundlePoints := by sorry
