-- Prove2me | Theorems.hex_88.hex_85.Thm_GlobalTheory_SplitPackageBound_splitBd_of_supplies
-- name    : GlobalTheory.SplitPackageBound.splitBd_of_supplies
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:09:07.254742+00:00
-- url     : https://prove2.me/theorems/8885859b-08b0-5520-9428-7b91acfd051a
-- title:
--   Split Package Bound: split Bd of supplies
-- statement:
--   The Split Package Bound construction uses the split Bd of supplies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SplitPrimeDepthContentBoundProof.lean#L123-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SplitPrimeDepthContentBoundProof.lean#L123-L158

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_e5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitPrimeDepthContentBoundProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth
open scoped BigOperators
open GlobalTheory GlobalTheory.SplitPackageBound

theorem GlobalTheory.SplitPackageBound.splitBd_of_supplies (hC : RF.CHSupply) (hM : RF.MONSupply) : SplitBd := by sorry
