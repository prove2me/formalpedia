-- Prove2me | Theorems.hex_b4.hex_76.Thm_GlobalTheory_RSJ_Model_detPow_pos
-- name    : GlobalTheory.RSJ.Model.detPow_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:23:59.179159+00:00
-- url     : https://prove2.me/theorems/b476d374-eb03-5c2f-a3d8-5f746900567b
-- title:
--   Model: det Pow pos
-- statement:
--   The Model construction uses the det Pow pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NegOneNotMemNatLat.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NegOneNotMemNatLat.lean#L86-L87

import Mathlib
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NegOneNotMemNatLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.RSJ GlobalTheory.RSJ.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.RSJ.Model.detPow_pos (x : ℝ) (g : GA E a) : 0 < detPow E a x g := by sorry
