-- Prove2me | Theorems.hex_51.hex_88.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbar_dholo_comm
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dbar_dholo_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:35:34.056398+00:00
-- url     : https://prove2.me/theorems/51883b8b-f90b-4141-810c-32fce3edb0b8
-- title:
--   Flat Acyc: dbar dholo comm
-- statement:
--   The Flat Acyc construction uses the dbar dholo comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L68-L75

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

theorem GlobalTheory.TorsionForm.FlatAcyc.dbar_dholo_comm {F : (Fin g → ℂ) → W} (hF : ContDiff ℝ 2 F) (z v w : Fin g → ℂ) :
    d01 (fun z' => d10 F z' v) z w = d10 (fun z' => d01 F z' w) z v := by sorry
