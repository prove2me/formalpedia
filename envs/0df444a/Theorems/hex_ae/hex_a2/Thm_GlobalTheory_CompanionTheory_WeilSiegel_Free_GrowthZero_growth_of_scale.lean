-- Prove2me | Theorems.hex_ae.hex_a2.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_GrowthZero_growth_of_scale
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Free.GrowthZero.growth_of_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:25:57.261183+00:00
-- url     : https://prove2.me/theorems/aea294ed-d789-5b6e-9590-98b287da0235
-- title:
--   Growth Zero: growth of scale
-- statement:
--   The Growth Zero construction uses the growth of scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteVolumeRankOneEuler.lean#L18-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteVolumeRankOneEuler.lean#L18-L61

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_a0.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteVolumeRankOneProductStatement
import Definitions.hex_1d.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeRankOneStandardStatement
import Definitions.hex_23.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensitiesProductConverges
import Definitions.hex_e6.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteVolumeRankOneEuler
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.GrowthZero
open GlobalTheory.CompanionTheory.SW.Growth
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d M : ℕ}

theorem GlobalTheory.CompanionTheory.WeilSiegel.Free.GrowthZero.growth_of_scale (b : Module.Basis (Fin d) F E)
    (μ : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin 1 → Fin M → Fv F v ⊗[F] E))
    (hscale : ∀ (v : HeightOneSpectrum (𝓞 F)) (a e : ℕ), 0 < a → Ideal.span {(a : 𝓞 F)} ≤ v.asIdeal ^ e →
      ¬ Ideal.span {(a : 𝓞 F)} ≤ v.asIdeal ^ (e + 1) →
      μ v (dilSet b v a) = ENNReal.ofReal ((Ideal.absNorm v.asIdeal : ℝ) ^ (e * (2 * M - 2))) * μ v (latV b v))
    (hfin : ∀ v, μ v (latV b v) < ⊤)
    (hsum : Summable fun v => |(μ v (latV b v)).toReal - 1|)
    (hne : ∀ v, μ v ≠ 0) :
    (∀ a : ℕ, 0 < a → ∀ v, μ v (dilSet b v a) < ⊤) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℕ, ∃ a : ℕ, k < a ∧
        κ * (a : ℝ) ^ (Module.finrank ℚ F * (2 * M - 2)) ≤ ∏' v, (μ v (dilSet b v a)).toReal := by sorry
