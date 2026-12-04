-- Prove2me | Theorems.hex_a4.hex_94.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fourier_selfDual_mem_schwartzBruhat_3b80faf2f000
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fourier_selfDual_mem_schwartzBruhat_3b80faf2f000
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:16:15.978423+00:00
-- url     : https://prove2.me/theorems/a4946852-15b5-5993-81ce-e1d1ec6ac4be
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord fourier self Dual mem schwartz Bruhat 3b80faf2f000: P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord fourier self Dual me
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord fourier self Dual mem schwartz Bruhat 3b80faf2f000 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord fourier self Dual mem schwartz Bruhat 3b80faf2f000 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L93-L98

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
variable {G N χ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fourier_selfDual_mem_schwartzBruhat_3b80faf2f000 (hNG : N * G = 1) (hGN : G * N = 1)
    (hχ : ∀ x y, χ x y = (adelicChar K (∑ i, e x i * (G.map (algebraMap K 𝔸[K]) *ᵥ e y) i) : ℂ))
    {f : V → ℂ} (hf : f ∘ e.symm ∈ schwartzBruhatPi K ι) :
    (fun y => ∫ x, f x * χ x y ∂(mu0 e)) ∘ e.symm ∈ schwartzBruhatPi K ι := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«FouCoord».«fourier_selfDual_mem_schwartzBruhat» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fourier_selfDual_mem_schwartzBruhat_3b80faf2f000
