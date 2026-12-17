-- Prove2me | Theorems.hex_8d.hex_78.Thm_GlobalTheory_PolDeg_refine_monomial_of_polarised
-- name    : GlobalTheory.PolDeg.refine_monomial_of_polarised
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:48:27.604765+00:00
-- url     : https://prove2.me/theorems/8d78c4cc-28fe-5c56-8a79-cab3501bb3ee
-- title:
--   Pol Deg: refine monomial of polarised
-- statement:
--   The Pol Deg construction uses the refine monomial of polarised property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RefinePolarisedMonomialPeriodsMonomialData.lean#L25-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RefinePolarisedMonomialPeriodsMonomialData.lean#L25-L75

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_eb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricPolarisationFiniteExtensionStatement
import Definitions.hex_16.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricDataComparePolarisedUpToFunctionStatement
import Definitions.hex_35.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricTwoCocycleFreeAbelianIsCoboundaryStatement
import Definitions.hex_d3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinesPolarisedDataRescaleCoboundaryStatement
import Definitions.hex_51.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomEvenDefectBimultiplicativePeriodsStatement
import Definitions.hex_7d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeRawDegenerationDataInjectiveStatement
import Definitions.hex_9c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinesPolarisedDataBaseChangeSymmetricStatement
import Definitions.hex_82.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenDefectDegenerationDataBaseChangeStatement
import Definitions.hex_78.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialTrivialisationSqrtRefinedPolarisedStatement
import Definitions.hex_d7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataOfMonomialEvenBimultiplicativeStatement
import Definitions.hex_ce.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqrtLatticeHomFiniteExtensionCompleteStatement
import Definitions.hex_53.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedPeriodComparisonSymmCocycleStatement
import Definitions.hex_f1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauBimultOfRefinesPolarisedDataStatement
import Definitions.hex_95.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescaleDegDataTrivialisationsPsiEvenOfSqrtStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinePolarisedMonomialPeriodsMonomialData
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.PolDeg.refine_monomial_of_polarised : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (Q : Data R) (m : ℕ) (t : Fin m → R) (δ : Fin m → LinearMap.BilinForm ℤ Q.X), IsCN R → Q.IsMonomialTau t δ → (∀ i, t i ∈ maximalIdeal R) → (∀ i, t i ≠ 0) → (∀ i y z, δ i y z = δ i z y) → (∀ i y, 0 ≤ δ i y y) → (∀ y, y ≠ 0 → ∃ i, 0 < δ i y y) → ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (_ : IsLocalRing R') (ρ : R →+* R') (r : Fin m → R') (D : DegData R' (maximalIdeal R')) (e : D.toPre.X ≃+ Q.X), IsCN R' ∧ Function.Injective ρ ∧ ρ.Finite ∧ IsLocalHom ρ ∧ (∀ i, r i ^ 2 = ρ (t i)) ∧ Refines Q ρ D.toPre e ∧ IsMonomial D.toPre r fun i => (2 : ℤ) • pull e.toIntLinearEquiv.toLinearMap (δ i) := by sorry
