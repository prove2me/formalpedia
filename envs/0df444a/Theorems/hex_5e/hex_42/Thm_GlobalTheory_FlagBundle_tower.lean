-- Prove2me | Theorems.hex_5e.hex_42.Thm_GlobalTheory_FlagBundle_tower
-- name    : GlobalTheory.FlagBundle.tower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:00:14.801482+00:00
-- url     : https://prove2.me/theorems/5e42bcb1-11e7-55c2-ba8f-83de098b7c2d
-- title:
--   Flag Bundle: tower
-- statement:
--   The Flag Bundle construction uses the tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothOfAlgClosedUnif.lean#L62-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothOfAlgClosedUnif.lean#L62-L96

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
import Theorems.hex_50.hex_47.Thm_GlobalTheory_Degen_FormalEmb_tower
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_Unif_PolyStep_tower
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

theorem GlobalTheory.FlagBundle.tower {F : Type} [Field F] {ι : Type} [Fintype ι] {m : ι → ℕ} (n : ℕ) :
    ∀ {Ω : Type} [Field Ω] [Algebra F Ω] (M : RatModel F Ω) (d : ℕ) {k : ι → ℕ} (S : Fr M m k), Good M d → k ≤ m →
      ∑ τ, (m τ - k τ) = n → ∃ (Y : GlobalTheory.ProjVar.Var F) (φ : Ω →ₐ[F] Y.Fn) (f : Y.X ⟶ M.Z) (S' : Fr (ratOf Y) m m),
        Y.dim = d + ∑ τ, (m τ - k τ).choose 2 ∧ Refines S S' φ f := by sorry
