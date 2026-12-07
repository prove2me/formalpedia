-- Prove2me | Theorems.hex_57.hex_18.Thm_Ad3_GA_majorantEstimates_row_two
-- name    : Ad3.GA.majorantEstimates.row_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:39.509638+00:00
-- url     : https://prove2.me/theorems/57185341-86e5-596a-aaaf-e95fe2db593b
-- title:
--   majorant Estimates: row two
-- statement:
--   The majorant Estimates construction uses the row two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L391-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L391-L395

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

theorem Ad3.GA.majorantEstimates.row_two {m : G3} {t : (𝔸[ℚ])ˣ} (r20 : (m : M3A) 2 0 = 0) (r21 : (m : M3A) 2 1 = 0)
    (r22 : (m : M3A) 2 2 = t) :
    (Pi.single 2 (1 : 𝔸[ℚ]) : Fin 3 → 𝔸[ℚ]) ᵥ* (m : M3A) = (t : 𝔸[ℚ]) • (Pi.single 2 (1 : 𝔸[ℚ]) : Fin 3 → 𝔸[ℚ]) := by sorry
