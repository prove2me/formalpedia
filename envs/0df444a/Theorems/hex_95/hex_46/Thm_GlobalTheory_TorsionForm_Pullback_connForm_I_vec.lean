-- Prove2me | Theorems.hex_95.hex_46.Thm_GlobalTheory_TorsionForm_Pullback_connForm_I_vec
-- name    : GlobalTheory.TorsionForm.Pullback.connForm_I_vec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:41:13.693804+00:00
-- url     : https://prove2.me/theorems/954644c2-4135-4059-b54c-6d19c6cfb951
-- title:
--   Pullback: conn Form I vec
-- statement:
--   The Pullback construction uses the conn Form I vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L126-L133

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

theorem GlobalTheory.TorsionForm.Pullback.connForm_I_vec (b v : E) (w : Ext (n + n + g)) :
    connForm τ b (Complex.I • v) w = -Complex.I • connForm τ b v w := by sorry
