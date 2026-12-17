-- Prove2me | Theorems.hex_78.hex_75.Thm_GlobalTheory_SelfInterImage_semilinear_gen
-- name    : GlobalTheory.SelfInterImage.semilinear_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:17:15.000959+00:00
-- url     : https://prove2.me/theorems/7875bd64-b40d-5474-a175-b31e0b60da57
-- title:
--   Self Inter Image: semilinear gen
-- statement:
--   The Self Inter Image construction uses the semilinear gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsHeightLowerBound.lean#L128-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsHeightLowerBound.lean#L128-L164

import Mathlib
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FsSumPos
import Definitions.hex_96.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterShiftLeOfBase
import Definitions.hex_86.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FubiniStudyChowHeight_a61d9f133da7044d
import Definitions.hex_17.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousRenameCastLE
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_53.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KrullDimOneOfFiniteGeneric
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Definitions.hex_39.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameConjugateEmbeddingEqConjMulUnitary
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_78.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInverseCoordinateNormalFormStatement
import Definitions.hex_2d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryConjugateMatrixFamilyStatement
import Definitions.hex_37.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormCoordinateSubstitutionStatement
import Definitions.hex_2c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartGenericPointFunctionStatement
import Definitions.hex_6f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartSurjectiveFunctionStatement
import Definitions.hex_e2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMetricUnitaryGaugeStatement
import Definitions.hex_6e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsHeightLowerBound
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.ChowHt GlobalTheory.CompHt
open scoped Classical
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.SelfInterImage
variable {K V Ω : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [Field Ω] [Algebra K Ω]

theorem GlobalTheory.SelfInterImage.semilinear_gen {W : Submodule (𝓞 K) V} {N n : ℕ} {b : Module.Basis (Fin N) K V} {g : Matrix (Fin N) (Fin n) K}
    {c : Matrix (Fin n) (Fin N) K} {gw : Fin n → W} (σ : K →+* ℂ) (ℓ : W → ℂ)
    (hg : ∀ k, (gw k : V) = ∑ j, g j k • b j) (hc : ∀ j, b j = ∑ k, c k j • (gw k : V))
    (hℓ : ∀ (m : ℕ) (β : Fin m → 𝓞 K) (u : Fin m → W) (x : W), (x : V) = ∑ k, β k • (u k : V) →
      ℓ x = ∑ k, σ (β k : K) * ℓ (u k)) (k : Fin n) :
    ℓ (gw k) = ∑ j, σ (g j k) * ∑ l, σ (c l j) * ℓ (gw l) := by sorry
