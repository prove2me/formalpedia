-- Prove2me | Theorems.hex_53.hex_d7.Thm_GlobalTheory_TorsionForm_Pullback_dbar_add_function
-- name    : GlobalTheory.TorsionForm.Pullback.dbar_add_function
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:41:17.15599+00:00
-- url     : https://prove2.me/theorems/53d78d23-f93f-5c8a-b2f6-be5ef934b3ba
-- title:
--   Pullback: dbar add function
-- statement:
--   The Pullback construction uses the dbar add function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L205-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L205-L207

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

theorem GlobalTheory.TorsionForm.Pullback.dbar_add_function (hs : DifferentiableAt ℝ s P) (ht : DifferentiableAt ℝ t P) (v : Pt E g) :
    d01 (fun Q => s Q + t Q) P v = d01 s P v + d01 t P v := by sorry
