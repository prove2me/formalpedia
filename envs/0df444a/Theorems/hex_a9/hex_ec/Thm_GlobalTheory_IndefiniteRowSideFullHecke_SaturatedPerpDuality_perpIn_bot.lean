-- Prove2me | Theorems.hex_a9.hex_ec.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SaturatedPerpDuality_perpIn_bot
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SaturatedPerpDuality.perpIn_bot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:30.91767+00:00
-- url     : https://prove2.me/theorems/a9ecb336-9d23-5ce2-a6f9-7d8c657581f9
-- title:
--   Saturated Perp Duality: perp In bot
-- statement:
--   The Saturated Perp Duality construction uses the perp In bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/SaturatedPerpDuality.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/SaturatedPerpDuality.lean#L30-L37

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_f9.hex_10.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SaturatedPerpDuality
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SaturatedPerpDuality
open Formalism.MainNotions.S GlobalTheory.Count

theorem GlobalTheory.IndefiniteRowSideFullHecke.SaturatedPerpDuality.perpIn_bot (I : AutInst) (x : I.GA) : perpIn I x ⊥ = lamX I x := by sorry
