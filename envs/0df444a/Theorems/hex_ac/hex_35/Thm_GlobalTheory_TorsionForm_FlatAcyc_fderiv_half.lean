-- Prove2me | Theorems.hex_ac.hex_35.Thm_GlobalTheory_TorsionForm_FlatAcyc_fderiv_half
-- name    : GlobalTheory.TorsionForm.FlatAcyc.fderiv_half
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:40:30.93369+00:00
-- url     : https://prove2.me/theorems/ac35c9b3-eba4-4a75-bb76-0617dccd560d
-- title:
--   Flat Acyc: fderiv half
-- statement:
--   The Flat Acyc construction uses the fderiv half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L35-L48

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

theorem GlobalTheory.TorsionForm.FlatAcyc.fderiv_half {F : (Fin g → ℂ) → W} (hF : ContDiff ℝ 2 F) (s : ℂ) (v z w : Fin g → ℂ) :
    fderiv ℝ (fun z' => (1 / 2 : ℂ) • (fderiv ℝ F z' v + s • fderiv ℝ F z' (Complex.I • v))) z w =
      (1 / 2 : ℂ) • (fderiv ℝ (fderiv ℝ F) z w v + s • fderiv ℝ (fderiv ℝ F) z w (Complex.I • v)) := by sorry
