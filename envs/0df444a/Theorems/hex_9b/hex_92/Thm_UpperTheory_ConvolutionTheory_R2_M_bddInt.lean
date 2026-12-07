-- Prove2me | Theorems.hex_9b.hex_92.Thm_UpperTheory_ConvolutionTheory_R2_M_bddInt
-- name    : UpperTheory.ConvolutionTheory.R2.M.bddInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:09:39.456884+00:00
-- url     : https://prove2.me/theorems/9b9267dd-8ca1-59bb-8d3a-f86b628dd8f6
-- title:
--   M: bdd Int
-- statement:
--   The M construction uses the bdd Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ReductionDomains/BddInt.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ReductionDomains/BddInt.lean#L11-L24

import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_1e.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_ImportsRest
import Definitions.hex_8f.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_VolD
import Definitions.hex_a2.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_BddInt
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open scoped Classical ENNReal NNReal Pointwise
open UpperTheory.ConvolutionTheory.R2

theorem UpperTheory.ConvolutionTheory.R2.M.bddInt :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (M₀ : Meas F), ∃ c : ℝ, 0 < c ∧ ∀ (u : G1 F → ℂ) (B : ℝ), (∀ γ g, ‖u (ratS F γ * g)‖ = ‖u g‖) → (∀ (b : A F) (a : (A F)ˣ), ∀ k ∈ KK F, c ≤ ab a → ‖u (nU b * mD a * k)‖ ≤ B) → (∀ g, ‖u g‖ ≤ B) ∧ (AEStronglyMeasurable u (M₀.μ.restrict M₀.D) → IntegrableOn u M₀.D M₀.μ) := by sorry
