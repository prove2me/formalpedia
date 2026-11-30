-- Prove2me | Theorems.hex_ba.hex_00.Thm_GlobalTheory_TorsionForm_Pullback_hor_real
-- name    : GlobalTheory.TorsionForm.Pullback.hor_real
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:29:30.516794+00:00
-- url     : https://prove2.me/theorems/ba004654-5341-4627-a229-de229f6e2165
-- title:
--   Pullback: hor real
-- statement:
--   The Pullback construction uses the hor real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L113-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L113-L114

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

theorem GlobalTheory.TorsionForm.Pullback.hor_real (Q : Pt E g) (v : E) (r : ℝ) : hor τ Q (r • v) = r • hor τ Q v := by sorry
