-- Prove2me | Theorems.hex_85.hex_22.Thm_GlobalTheory_GLq_GGDeg_card_uniUp_mat
-- name    : GlobalTheory.GLq.GGDeg.card_uniUp_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:13:39.740797+00:00
-- url     : https://prove2.me/theorems/85229bad-a3f3-54f3-89cf-c6aadfa3f33a
-- title:
--   GGDeg: card uni Up mat
-- statement:
--   The GGDeg construction uses the card uni Up mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GgOneAndIsClass.lean#L16-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GgOneAndIsClass.lean#L16-L43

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

theorem GlobalTheory.GLq.GGDeg.card_uniUp_mat (n : ℕ) :
    (Finset.univ.filter fun M : Mt g n => IsUniUp M).card = ∏ i : Fin n, g ^ (i : ℕ) := by sorry
