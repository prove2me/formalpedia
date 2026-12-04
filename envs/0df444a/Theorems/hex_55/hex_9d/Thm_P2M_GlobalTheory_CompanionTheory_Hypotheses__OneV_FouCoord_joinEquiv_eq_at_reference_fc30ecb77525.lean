-- Prove2me | Theorems.hex_55.hex_9d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_joinEquiv_eq_at_reference_fc30ecb77525
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_joinEquiv_eq_at_reference_fc30ecb77525
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:07.746748+00:00
-- url     : https://prove2.me/theorems/559d3eec-73a7-5a55-86d4-b3ae2c613eb2
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord join Equiv eq at reference fc30ecb77525: P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord join Equiv eq at reference fc30
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord join Equiv eq at reference fc30ecb77525 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord join Equiv eq at reference fc30ecb77525 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L121-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L121-L160

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_joinEquiv_eq_at_reference_fc30ecb77525 (hNG : N * G = 1) (hGN : G * N = 1) (hs : Gᵀ = G)
    (hχ : ∀ x y, χ x y = (adelicChar K (∑ i, e x i * (G.map (algebraMap K 𝔸[K]) *ᵥ e y) i) : ℂ))
    (dx : Measure V) (hdx : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.SelfDual dx χ) : dx = mu0 e := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«FouCoord».«joinEquiv_eq_at_reference» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_joinEquiv_eq_at_reference_fc30ecb77525
