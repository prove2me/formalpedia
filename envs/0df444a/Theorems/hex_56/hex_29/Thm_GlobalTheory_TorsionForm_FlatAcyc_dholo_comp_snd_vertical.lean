-- Prove2me | Theorems.hex_56.hex_29.Thm_GlobalTheory_TorsionForm_FlatAcyc_dholo_comp_snd_vertical
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dholo_comp_snd_vertical
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:33:56.572152+00:00
-- url     : https://prove2.me/theorems/5629fda6-611e-5d7b-9c65-5417ce9c0027
-- title:
--   Flat Acyc: dholo comp snd vertical
-- statement:
--   The Flat Acyc construction uses the dholo comp snd vertical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointFibreOperator.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointFibreOperator.lean#L27-L30

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [SMul ℂ W]

theorem GlobalTheory.TorsionForm.FlatAcyc.dholo_comp_snd_vertical {F : (Fin g → ℂ) → W} {b : E} {z : Fin g → ℂ}
    (hF : DifferentiableAt ℝ F z) (v : Fin g → ℂ) :
    d10 (fun P : Pt E g => F P.2) (b, z) ((0 : E), v) = d10 F z v := by sorry
