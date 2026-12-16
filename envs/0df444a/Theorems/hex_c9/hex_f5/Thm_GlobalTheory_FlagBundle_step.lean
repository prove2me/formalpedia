-- Prove2me | Theorems.hex_c9.hex_f5.Thm_GlobalTheory_FlagBundle_step
-- name    : GlobalTheory.FlagBundle.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:57:37.444524+00:00
-- url     : https://prove2.me/theorems/c9f58803-3066-5404-b5ac-dbb6e4166f55
-- title:
--   Flag Bundle: step
-- statement:
--   The Flag Bundle construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothOfAlgClosedUnif.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothOfAlgClosedUnif.lean#L37-L60

import Mathlib
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriIff
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProjectiveBundleOfLatticeIsProjOverStatement
import Definitions.hex_33.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAffineSpaceCoveredMorphismStatement
import Definitions.hex_f9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjectiveBundlePointsOfRationalModelStatement
import Definitions.hex_95.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineSpaceCoveredSmoothOfRelativeDimensionAddStatement
import Definitions.hex_82.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeometricallyIntegralStatement
import Definitions.hex_e8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreservesRadicalPrincipalIdealsOfAffineSpaceCoveStatement
import Definitions.hex_86.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeDualBasisQuotientFrameBlockStatement
import Definitions.hex_cd.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdaptedFrameFamilyLongerFlagGenericLineStatement
import Definitions.hex_6c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueProjectiveBundleFlagRefinementStatement
import Definitions.hex_d1.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagRefinementBundleCompStatement
import Definitions.hex_86.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyFlagRefinementBundleOfGoodModelStatement
import Definitions.hex_dd.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReducedCartierDivisorOfSncClosedStatement
import Definitions.hex_8a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReducedEffectiveCartierDivisorPullbackStatement
import Definitions.hex_d2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLieEigenpartsFrameFamilyOverVarietyStatement
import Definitions.hex_58.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TautologicalFamilyRefinementCompatibleLieAlgebraStatement
import Definitions.hex_ac.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGradedLineDivisorsFullFlagStatement
import Definitions.hex_ab.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedPointOverOfLieEigenspaceFrameStatement
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenFrameBasePointLiftsUniqueFlagSpaceStatement
import Definitions.hex_1a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietiesComponentsSmoothGenericFibreStatement
import Definitions.hex_7e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceDimensionEqSumChooseStatement
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnif
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier

theorem GlobalTheory.FlagBundle.step {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (M : RatModel F Ω) (d : ℕ) {ι : Type} [Finite ι]
    {m k : ι → ℕ} (S : Fr M m k) (hM : Good M d) (τ : ι) (hk : k τ < m τ) (k' : ι → ℕ) (h1 : k' τ = k τ + 1)
    (h2 : ∀ τ', τ' ≠ τ → k' τ' = k τ') :
    ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra F Ω') (M' : RatModel F Ω') (φ : Ω →ₐ[F] Ω') (f : M'.Z ⟶ M.Z)
      (S' : Fr M' m k'), Good M' (d + (m τ - k τ - 1)) ∧ Refines S S' φ f := by sorry
