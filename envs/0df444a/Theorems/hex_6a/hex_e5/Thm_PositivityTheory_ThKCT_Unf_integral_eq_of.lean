-- Prove2me | Theorems.hex_6a.hex_e5.Thm_PositivityTheory_ThKCT_Unf_integral_eq_of
-- name    : PositivityTheory.ThKCT.Unf.integral_eq_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:25:58.758125+00:00
-- url     : https://prove2.me/theorems/6ae57654-e0eb-5928-8f15-bd4e915fcef5
-- title:
--   Unf: integral eq of
-- statement:
--   The Unf construction uses the integral eq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/UnfMain.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/UnfMain.lean#L18-L26

import Definitions.hex_d3.hex_8d.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfAbs
import Definitions.hex_13.hex_93.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfMain
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Set
open scoped ENNReal NNReal Pointwise
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N : Type} [TopologicalSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
  {μN : Measure N} [SigmaFinite μN] [IsFiniteMeasureOnCompacts μN] {nn : N → G} {ι : H →* G} {mm : T →* G} {χ : T →* ℝ≥0}
  (ν : Measure G) [ν.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure] (μT : Measure T) [μT.IsHaarMeasure]

theorem PositivityTheory.ThKCT.Unf.integral_eq_of {X : Type} [MeasurableSpace X] {μ₁ μ₂ : Measure X} {f : X → ℂ} (hf : Measurable f)
    (h : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → ∫⁻ x, ψ (f x) ∂μ₁ = ∫⁻ x, ψ (f x) ∂μ₂) : ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := by sorry
