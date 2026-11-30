-- Prove2me | Theorems.hex_71.hex_51.Thm_GlobalTheory_TorsionForm_Pullback_superconn_add_vec
-- name    : GlobalTheory.TorsionForm.Pullback.superconn_add_vec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:41:35.437591+00:00
-- url     : https://prove2.me/theorems/7151bf82-22dd-44b0-a89e-21578de62b39
-- title:
--   Pullback: superconn add vec
-- statement:
--   The Pullback construction uses the superconn add vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L186-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L186-L189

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
variable (s : Pt E g → Ext (n + n + g)) (Q : Pt E g)

theorem GlobalTheory.TorsionForm.Pullback.superconn_add_vec (β δ : Fin n → E) (u : ℝ) :
    superconn τ h (fun i => β i + δ i) u s Q =
      superconn τ h β u s Q + ∑ i, nabPiece τ h s Q i (δ i) := by sorry
