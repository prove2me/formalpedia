-- Prove2me | Theorems.hex_7c.hex_2b.Thm_GlobalTheory_DbarSmooth_contDiffOn_d10
-- name    : GlobalTheory.DbarSmooth.contDiffOn_d10
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:32.536619+00:00
-- url     : https://prove2.me/theorems/7c2becc1-6647-5cf6-bc4c-59587549b072
-- title:
--   Dbar Smooth: cont Diff On d10
-- statement:
--   The Dbar Smooth construction uses the cont Diff On d10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPlusAdjointSmooth.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarPlusAdjointSmooth.lean#L23-L28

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

theorem GlobalTheory.DbarSmooth.contDiffOn_d10 {m : ℕ} {U : Set (Pt E g)} (hU : IsOpen U) {s : Pt E g → Ext m}
    (hs : ContDiffOn ℝ ∞ s U) (v : Pt E g) : ContDiffOn ℝ ∞ (fun Q => d10 s Q v) U := by sorry
