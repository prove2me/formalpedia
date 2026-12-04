-- Prove2me | Theorems.hex_87.hex_12.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_integral_selfDual_eq_adelic_fourier_7cf1a9ac93ee
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_integral_selfDual_eq_adelic_fourier_7cf1a9ac93ee
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:16:23.862124+00:00
-- url     : https://prove2.me/theorems/871239b1-36f9-5711-a6ee-aa98dd618ef8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord integral self Dual eq adelic fourier 7cf1a9ac93ee: P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord integral self Dual eq
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord integral self Dual eq adelic fourier 7cf1a9ac93ee construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord integral self Dual eq adelic fourier 7cf1a9ac93ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L75-L81

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
set_option synthInstance.maxSize 1000
set_option maxSynthPendingDepth 1
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V]
  [BorelSpace V] [DecidableEq ι] (e : V ≃ₜ+ (ι → 𝔸[K]))
variable (G N : Matrix ι ι K) (χ : V → V → ℂ)

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_integral_selfDual_eq_adelic_fourier_7cf1a9ac93ee
    (hχ : ∀ x y, χ x y = (adelicChar K (∑ i, e x i * (G.map (algebraMap K 𝔸[K]) *ᵥ e y) i) : ℂ))
    (f : V → ℂ) (y : V) :
    ∫ x, f x * χ x y ∂(mu0 e) = adelicFourierPi K (f ∘ e.symm) (G.map (algebraMap K 𝔸[K]) *ᵥ e y) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«FouCoord».«integral_selfDual_eq_adelic_fourier» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_integral_selfDual_eq_adelic_fourier_7cf1a9ac93ee
