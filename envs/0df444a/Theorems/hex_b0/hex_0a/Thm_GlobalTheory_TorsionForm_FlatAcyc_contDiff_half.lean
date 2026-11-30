-- Prove2me | Theorems.hex_b0.hex_0a.Thm_GlobalTheory_TorsionForm_FlatAcyc_contDiff_half
-- name    : GlobalTheory.TorsionForm.FlatAcyc.contDiff_half
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:02.683156+00:00
-- url     : https://prove2.me/theorems/b00a6db9-4260-46cf-858a-e1028090689c
-- title:
--   Flat Acyc: cont Diff half
-- statement:
--   The Flat Acyc construction uses the cont Diff half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L22-L25

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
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
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {g : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [Module ℂ W]
  [SMulCommClass ℝ ℂ W] [ContinuousConstSMul ℂ W]

theorem GlobalTheory.TorsionForm.FlatAcyc.contDiff_half {F : (Fin g → ℂ) → W} (hF : ContDiff ℝ 2 F) (s : ℂ) (v : Fin g → ℂ) :
    ContDiff ℝ 1 (fun z => (1 / 2 : ℂ) • (fderiv ℝ F z v + s • fderiv ℝ F z (Complex.I • v))) := by sorry
