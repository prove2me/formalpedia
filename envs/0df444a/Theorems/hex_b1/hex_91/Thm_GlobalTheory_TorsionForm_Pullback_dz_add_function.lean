-- Prove2me | Theorems.hex_b1.hex_91.Thm_GlobalTheory_TorsionForm_Pullback_dz_add_function
-- name    : GlobalTheory.TorsionForm.Pullback.dz_add_function
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:41.848689+00:00
-- url     : https://prove2.me/theorems/b191c113-f3bd-40f5-9642-c424d5f67db3
-- title:
--   Pullback: dz add function
-- statement:
--   The Pullback construction uses the dz add function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L201-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L201-L203

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {s t : Pt E g → Ext (n + n + g)} {P : Pt E g}

theorem GlobalTheory.TorsionForm.Pullback.dz_add_function (hs : DifferentiableAt ℝ s P) (ht : DifferentiableAt ℝ t P) (v : Pt E g) :
    d10 (fun Q => s Q + t Q) P v = d10 s P v + d10 t P v := by sorry
