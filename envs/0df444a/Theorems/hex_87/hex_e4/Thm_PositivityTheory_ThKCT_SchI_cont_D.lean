-- Prove2me | Theorems.hex_87.hex_e4.Thm_PositivityTheory_ThKCT_SchI_cont_D
-- name    : PositivityTheory.ThKCT.SchI.cont_D
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:49:57.993388+00:00
-- url     : https://prove2.me/theorems/87e4d27c-b7a8-5910-8a3f-48412a75a380
-- title:
--   Sch I: cont D
-- statement:
--   The Sch I construction uses the cont D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/SchInt.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/SchInt.lean#L54-L58

import Mathlib
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_8d.hex_fc.Def_Development_WeilBound_ThetaLifts_SmallCones_SchInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open PositivityTheory.ThKCT.SchI
open scoped ContDiff NNReal BoundedContinuousFunction
open MeasureTheory Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {α : Type} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] {μ : Measure α}
  {G : α → SchwartzMap V ℂ} (hG : Continuous G) (hI : ∀ k j : ℕ, Integrable (fun a => SchwartzMap.seminorm ℂ k j (G a)) μ)
include hG hI
omit hI

theorem PositivityTheory.ThKCT.SchI.cont_D (j : ℕ) (x : V) : Continuous fun a => iteratedFDeriv ℝ j (G a) x := by sorry
