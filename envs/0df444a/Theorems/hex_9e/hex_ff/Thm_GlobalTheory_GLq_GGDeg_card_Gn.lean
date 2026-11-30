-- Prove2me | Theorems.hex_9e.hex_ff.Thm_GlobalTheory_GLq_GGDeg_card_Gn
-- name    : GlobalTheory.GLq.GGDeg.card_Gn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:23:49.528815+00:00
-- url     : https://prove2.me/theorems/9eff0570-509c-548b-b779-10f24bd189a0
-- title:
--   GGDeg: card Gn
-- statement:
--   The GGDeg construction uses the card Gn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GgOneAndIsClass.lean#L57-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GgOneAndIsClass.lean#L57-L75

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GgOneAndIsClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GGDeg
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.GGDeg.card_Gn (n : ℕ) : (Fintype.card (Gn g n) : ℂ) =
    (∏ i : Fin n, (g : ℂ) ^ (i : ℕ)) * ∏ i ∈ Finset.Icc 1 n, ((g : ℂ) ^ i - 1) := by sorry
