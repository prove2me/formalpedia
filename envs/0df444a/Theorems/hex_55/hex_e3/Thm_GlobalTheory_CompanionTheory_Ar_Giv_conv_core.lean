-- Prove2me | Theorems.hex_55.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Giv_conv_core
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.conv_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:56:41.251159+00:00
-- url     : https://prove2.me/theorems/55e3c2f0-ad06-52b8-a749-31558bf8941b
-- title:
--   Giv: conv core
-- statement:
--   The Giv construction uses the conv core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConvergenceStatementHolds.lean#L133-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConvergenceStatementHolds.lean#L133-L232

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_07.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactRWSublevel
import Definitions.hex_85.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MaMeasureEqOfConst
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_bb.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyRegularizationBoundStatement
import Definitions.hex_e8.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv

theorem GlobalTheory.CompanionTheory.Ar.Giv.conv_core {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (Θ L : LocPot X) (s : X → X → ℂ) {n : ℕ}
    (m : Fin n → ℕ) (W : Fin n → Set X) (hΘ : IsPotential A Θ) (hpos : IsPosPot A Θ)
    (hL : IsPotential A L) (hS : IsSection A L s) (hSNC : IsSNC A L s m W)
    (hnorm : ∀ y, logNormSec L s y ≤ 0)
    (th : Fin e → LocPot X) (ph : Fin e → X → ℝ) (phT : Fin e → ℝ → X → ℝ) (C₅ C t₀ : ℝ)
    (hW : ∀ i, IsSingWeight A L s (th i) (ph i) C₅)
    (hR : ∀ i, IsRegFamily A Θ L s (th i) (ph i) (phT i) C t₀)
    (hC2 : ∀ i, IsRegFamilyC2 A s (ph i) (phT i))
    (g : X → ℝ) (gT : ℝ → X → ℝ) (C₆ : ℝ) (hgc : ∀ t, ContinuousOn (gT t) (bdry s)ᶜ)
    (hgb : ∀ t y, y ∉ bdry s → |gT t y| ≤ C₆ * Real.log (rW L s y))
    (hgl : TendstoLocallyUniformlyOn gT g (𝓝[>] 0) (bdry s)ᶜ) :
    Integrable g (maMeasure A (fun i => th i + LocPot.ofFun (ph i) + Θ)) ∧
    (∀ᶠ t in 𝓝[>] 0, Integrable (gT t) (maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ))) ∧
    Tendsto (fun t => ∫ y, gT t y ∂maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ))
      (𝓝[>] 0) (𝓝 (∫ y, g y ∂maMeasure A (fun i => th i + LocPot.ofFun (ph i) + Θ))) := by sorry
