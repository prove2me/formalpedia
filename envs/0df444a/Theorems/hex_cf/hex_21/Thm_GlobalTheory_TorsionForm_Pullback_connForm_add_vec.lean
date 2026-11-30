-- Prove2me | Theorems.hex_cf.hex_21.Thm_GlobalTheory_TorsionForm_Pullback_connForm_add_vec
-- name    : GlobalTheory.TorsionForm.Pullback.connForm_add_vec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:41:28.675406+00:00
-- url     : https://prove2.me/theorems/cf21251d-94b3-4003-badf-6a29352c16a1
-- title:
--   Pullback: conn Form add vec
-- statement:
--   The Pullback construction uses the conn Form add vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L116-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L116-L124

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
variable (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)

theorem GlobalTheory.TorsionForm.Pullback.connForm_add_vec (b v v' : E) (w : Ext (n + n + g)) :
    connForm τ b (v + v') w = connForm τ b v w + connForm τ b v' w := by sorry
