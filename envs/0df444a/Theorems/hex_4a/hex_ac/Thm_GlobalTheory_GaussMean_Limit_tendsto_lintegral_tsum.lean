-- Prove2me | Theorems.hex_4a.hex_ac.Thm_GlobalTheory_GaussMean_Limit_tendsto_lintegral_tsum
-- name    : GlobalTheory.GaussMean.Limit.tendsto_lintegral_tsum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:47:12.532695+00:00
-- url     : https://prove2.me/theorems/4aaccf88-6eb8-5e51-9e11-44b330ecb43a
-- title:
--   Limit: tendsto lintegral tsum
-- statement:
--   The Limit construction uses the tendsto lintegral tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoTsumOfMonotone.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoTsumOfMonotone.lean#L18-L32

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_91.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensitiesStatement
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Definitions.hex_55.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoTsumOfMonotone
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean Filter Topology
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Limit

theorem GlobalTheory.GaussMean.Limit.tendsto_lintegral_tsum {α ι : Type*} [MeasurableSpace α] [Countable ι] (μ : Measure α)
    (p : ι → α → Prop) (hp : ∀ y, MeasurableSet {x | p y x}) (f : ℕ → ι → α → ENNReal) (g : ι → α → ENNReal)
    (hf : ∀ k y, Measurable (f k y)) (hm : ∀ y x, Monotone fun k => f k y x)
    (ht : ∀ y x, Tendsto (fun k => f k y x) atTop (𝓝 (g y x))) :
    Tendsto (fun k => ∫⁻ x, (∑' y : {y // p y x}, f k y.1 x) ∂μ) atTop
      (𝓝 (∫⁻ x, (∑' y : {y // p y x}, g y.1 x) ∂μ)) := by sorry
