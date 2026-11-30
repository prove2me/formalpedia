-- Prove2me | Theorems.hex_c1.hex_2a.Thm_GlobalTheory_GLq_Model_toG_coe
-- name    : GlobalTheory.GLq.Model.toG_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:08:32.989053+00:00
-- url     : https://prove2.me/theorems/c12a6080-7227-5179-9866-fd6471b55d82
-- title:
--   Model: to G coe
-- statement:
--   The Model construction uses the to G coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemRootsBarXSubC.lean#L280-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemRootsBarXSubC.lean#L280-L282

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Model
open Polynomial Formalism.CyclotomicNorms
variable (g : ℕ) [hg : Fact g.Prime]
open Formalism.MainNotions.ArithmeticCylinders
variable {g}

theorem GlobalTheory.GLq.Model.toG_coe {n : ℕ} (x : Gn g n) : toG (x : Mt g n) = x := by sorry
