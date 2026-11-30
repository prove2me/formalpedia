-- Prove2me | Theorems.hex_ba.hex_de.Thm_GlobalTheory_DbarSmooth_contDiffOn_d10_scalar
-- name    : GlobalTheory.DbarSmooth.contDiffOn_d10_scalar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:29.309857+00:00
-- url     : https://prove2.me/theorems/bade6641-cb35-549f-a263-9b43d2cec1df
-- title:
--   Dbar Smooth: cont Diff On d10 scalar
-- statement:
--   The Dbar Smooth construction uses the cont Diff On d10 scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPlusAdjointSmooth.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPlusAdjointSmooth.lean#L30-L35

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_84.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPlusAdjointSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DbarSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.DbarSmooth.contDiffOn_d10_scalar {U : Set (Pt E g)} (hU : IsOpen U) {f : Pt E g → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (v : Pt E g) : ContDiffOn ℝ ∞ (fun Q => d10 f Q v) U := by sorry
