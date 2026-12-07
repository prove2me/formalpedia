-- Prove2me | Theorems.hex_79.hex_0a.Thm_Ad3_GA_majorantEstimates_algV
-- name    : Ad3.GA.majorantEstimates.algV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:19.970478+00:00
-- url     : https://prove2.me/theorems/790a19d1-db9d-56c2-83f7-0543ae5116a8
-- title:
--   majorant Estimates: alg V
-- statement:
--   The majorant Estimates construction uses the alg V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L405-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L405-L481

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_c0.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeWeightThreeStatement
import Definitions.hex_39.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicColumnNormLowerStatement
import Definitions.hex_f6.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicNormRatVectorBoundStatement
import Definitions.hex_e6.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatDoubleCosetEqOfRowDetStatement
import Definitions.hex_2b.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReductionStatement
import Definitions.hex_25.hex_26.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_OrderedCechToCatCochainsOneApplyValueAtSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing
open Ad3 Ad3.GA
local notation "M3A" => Matrix (Fin 3) (Fin 3) 𝔸[ℚ]
open Ad3.GA.majorantEstimates
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ

theorem Ad3.GA.majorantEstimates.algV (γ : GL (Fin 2) ℚ) {m β : G3} (hβ : β ∈ (Reduction.adelicBorel : Subgroup G3))
    (e : dia (e2 γ * sw) * m = β) (t1 t2 t3 : (𝔸[ℚ])ˣ) (h1 : (β : M3A) 0 0 = t1) (h2 : (β : M3A) 1 1 = t2)
    (h3 : (β : M3A) 2 2 = t3) :
    algebraMap ℚ 𝔸[ℚ] ((γ : Matrix (Fin 2) (Fin 2) ℚ) 1 0 / (γ : Matrix (Fin 2) (Fin 2) ℚ).det) =
        ((t1 * t2⁻¹ : (𝔸[ℚ])ˣ) : 𝔸[ℚ]) * (-(m : M3A) 2 1 * ((m⁻¹ : G3) : M3A) 0 1) ∧
      algebraMap ℚ 𝔸[ℚ] ((γ : Matrix (Fin 2) (Fin 2) ℚ) 1 1 / (γ : Matrix (Fin 2) (Fin 2) ℚ).det) =
        ((t1 * t2⁻¹ : (𝔸[ℚ])ˣ) : 𝔸[ℚ]) * ((m : M3A) 0 1 * ((m⁻¹ : G3) : M3A) 0 1) ∧
      algebraMap ℚ 𝔸[ℚ] ((γ : Matrix (Fin 2) (Fin 2) ℚ).det)⁻¹ =
        ((t2 * t3⁻¹ : (𝔸[ℚ])ˣ) : 𝔸[ℚ]) * ((t1 * t2⁻¹ : (𝔸[ℚ])ˣ) : 𝔸[ℚ]) ^ 2 *
          (-(m : M3A).det * ((m⁻¹ : G3) : M3A) 0 1 ^ 3) ∧
      (m : M3A) 0 0 = 0 ∧ (m : M3A) 1 0 = t1 ∧ (m : M3A) 2 0 = 0 ∧
      algebraMap ℚ 𝔸[ℚ] ((γ : Matrix (Fin 2) (Fin 2) ℚ) 1 0) * (m : M3A) 0 1 +
        algebraMap ℚ 𝔸[ℚ] ((γ : Matrix (Fin 2) (Fin 2) ℚ) 1 1) * (m : M3A) 2 1 = 0 ∧
      algebraMap ℚ 𝔸[ℚ] ((γ : Matrix (Fin 2) (Fin 2) ℚ) 1 0) * (m : M3A) 0 2 +
        algebraMap ℚ 𝔸[ℚ] ((γ : Matrix (Fin 2) (Fin 2) ℚ) 1 1) * (m : M3A) 2 2 = t3 := by sorry
