-- Prove2me | Theorems.hex_d0.hex_c3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiAbs_per_unfold_159ad21dc7e3
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiAbs_per_unfold_159ad21dc7e3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:32:22.098816+00:00
-- url     : https://prove2.me/theorems/d0c31d76-7918-5f69-905b-a33f96d078f0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Poi Abs per unfold 159ad21dc7e3: P2 M Global Theory Companion Theory Hypotheses  One V Poi Abs per unfold 159ad21dc7e3
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Poi Abs per unfold 159ad21dc7e3 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Poi Abs per unfold 159ad21dc7e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralEqTsumFd.lean#L127-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralEqTsumFd.lean#L127-L138

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_dd.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqZeroOfFourierCoefficientsVanish
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_d7.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralEqTsumFd
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.PoiAbs
variable {V C : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
  [T2Space V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] [AddCommGroup C] [Countable C]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiAbs_per_unfold_159ad21dc7e3 {ι : C →+ V} (hι : Function.Injective ι) {μ : Measure V} [μ.IsAddHaarMeasure]
    {D : Set V} (hD : IsAddFundamentalDomain ι.range D μ) {f e : V → ℂ} (hfi : Integrable f μ)
    (he : Continuous e) (hen : ∀ x, ‖e x‖ = 1) (hep : ∀ x c, e (x + ι c) = e x) :
    ∫ b in D, per ι f b * e b ∂μ = ∫ b, f b * e b ∂μ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«PoiAbs».«per_unfold» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_PoiAbs_per_unfold_159ad21dc7e3
