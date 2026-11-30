-- Prove2me | Theorems.hex_81.hex_ad.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_dbar_contDiffOn
-- name    : GlobalTheory.TorsionForm.SuperconnSmooth.dbar_contDiffOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:00.708876+00:00
-- url     : https://prove2.me/theorems/81adff0c-f9b2-5e56-ac18-e477d78b9c96
-- title:
--   Superconn Smooth: dbar cont Diff On
-- statement:
--   The Superconn Smooth construction uses the dbar cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionContDiffOn.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionContDiffOn.lean#L43-L49

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.SuperconnSmooth
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {U : Set V}

theorem GlobalTheory.TorsionForm.SuperconnSmooth.dbar_contDiffOn (hU : IsOpen U) {f : V → W} (hf : ContDiffOn ℝ ∞ f U) {v : V → V}
    (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (fun P => d01 f P (v P)) U := by sorry
