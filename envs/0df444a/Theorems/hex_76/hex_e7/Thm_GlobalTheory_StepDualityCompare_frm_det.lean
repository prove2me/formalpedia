-- Prove2me | Theorems.hex_76.hex_e7.Thm_GlobalTheory_StepDualityCompare_frm_det
-- name    : GlobalTheory.StepDualityCompare.frm_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:13:24.426355+00:00
-- url     : https://prove2.me/theorems/76e759d8-a7be-5e4e-a1f4-ffff16469b12
-- title:
--   Step Duality Compare: frm det
-- statement:
--   The Step Duality Compare construction uses the frm det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FgOfHtNeZero.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FgOfHtNeZero.lean#L16-L32

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SaturatedDuality
import Definitions.hex_f9.hex_10.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SaturatedPerpDuality
import Definitions.hex_93.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FgOfHtNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.StepDualityCompare
open Formalism.MainNotions.S GlobalTheory.Count

theorem GlobalTheory.StepDualityCompare.frm_det (I : AutInst) (x : I.GA) (w : InfinitePlace I.E) : IsUnit (frm I x w).det := by sorry
