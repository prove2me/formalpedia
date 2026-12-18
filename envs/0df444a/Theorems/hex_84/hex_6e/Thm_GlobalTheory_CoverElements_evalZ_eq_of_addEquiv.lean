-- Prove2me | Theorems.hex_84.hex_6e.Thm_GlobalTheory_CoverElements_evalZ_eq_of_addEquiv
-- name    : GlobalTheory.CoverElements.evalZ_eq_of_addEquiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:46:54.634639+00:00
-- url     : https://prove2.me/theorems/846e4338-5e0b-5262-bcc7-a8f51fa20787
-- title:
--   Cover Elements: eval Z eq of add Equiv
-- statement:
--   The Cover Elements construction uses the eval Z eq of add Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStalkElementsApproxLeadingTermQuotients.lean#L171-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStalkElementsApproxLeadingTermQuotients.lean#L171-L178

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_3e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdlAlongComapEq
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_2b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldMapFiniteOfQuasiFinite
import Definitions.hex_25.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyClosureExtensionAbelianScheme
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinePolarisedMonomialPeriodsMonomialData
import Definitions.hex_13.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkIdPow
import Definitions.hex_80.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqLeOfForallNonneg
import Definitions.hex_72.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitExistsAfterFiniteExtensionOfCompleteDVRStatement
import Definitions.hex_48.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproximateSeriesLeadingTermFourierSystemStatement
import Definitions.hex_69.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCorrectionApproximateIdealSectionsStatement
import Definitions.hex_cb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisationNormalisedBlowupSiegelModelStatement
import Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlowupChartIdealSheafEqSpanMonomialStatement
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkElementsApproxLeadingTermQuotients
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CoverElements

theorem GlobalTheory.CoverElements.evalZ_eq_of_addEquiv (φ : InvFun ℤ) {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (mX : Module ℤ X)
    (fX : @Module.Finite ℤ X _ _ mX) [Module.Finite ℤ Y] (e : X ≃+ Y)
    {β : @LinearMap.BilinForm ℤ _ X _ (AddCommGroup.toIntModule X)} {β' : LinearMap.BilinForm ℤ Y} (h : ∀ a b, β a b = β' (e a) (e b)) :
    @InvFun.evalZ ℤ _ φ X _ mX fX β = φ.evalZ β' := by sorry
