-- Prove2me | Theorems.hex_94.hex_72.Thm_N25_GlobalKummer_division_quotient_map_zero
-- name    : N25.GlobalKummer.division_quotient_map_zero
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:07:41.911139+00:00
-- url     : https://prove2.me/theorems/947275ae-18c2-4285-b27f-d34a95839dc7
-- title:
--   The division class maps trivially to the cyclotomic quotient
-- statement:
--   Under the cyclotomic relation, the frozen exact filtration of $V$, and the ordinary finite-flat hypothesis at $71$, take $P\in M$ and $Q\in J$ with $π(Q)=P$. If $q:V\to 𝔽_{71}(χ_{71})$ is the quotient map and $[c_{P,Q}]\in H^1(G_{ℚ},V)$ is the division class, then $$q_*[c_{P,Q}]=0\quad\text{in }H^1(G_{ℚ},𝔽_{71}(χ_{71})).$$ This is the exact-sequence formulation of the vanishing needed for the subsequent cohomological lift.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_79.hex_9e.Def_N25_GlobalKummerQuotient
import Definitions.hex_3a.hex_ab.Def_N25_GlobalKummerRamification
import Definitions.hex_43.hex_1c.Def_N25_LocalKummerKernel
import Definitions.hex_b2.hex_c5.Def_N25_KummerFactorization
import Definitions.hex_ed.hex_ab.Def_N25_LocalKummerEquivariance
import Theorems.hex_8d.hex_42.Thm_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Theorems.hex_99.hex_f5.Thm_ModularCurve_reductionQExpModL_gammaH_smul_eq_self_of_mem_inertiaSubgroupIn
import Theorems.hex_17.hex_8f.Thm_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
import Definitions.hex_c1.hex_33.Def_N25
import Theorems.hex_84.hex_44.Thm_ModularCurve_exists_finiteDimensional_forall_mem_fixingSubgroup_smul_eq_place_laurentBaseChange
import Theorems.hex_e1.hex_e4.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_qExpFunctionFieldC
import Theorems.hex_5a.hex_d7.Thm_groupCohomology_exists_isUnramifiedOutside_forall_apply_eq_one_of_smooth
import Definitions.hex_ea.hex_c3.Def_N25_GlobalKummerSequence
import Definitions.hex_42.hex_b8.Def_GroupCohomology_Kummer
import Theorems.hex_f3.hex_3b.Thm_groupCohomology_Kummer_exists_kummerCocycle_eq_of_isMulCocycle1_of_level
import Definitions.hex_eb.hex_92.Def_N25_LocalFiniteFlatClasses
import Definitions.hex_1d.hex_ed.Def_N25_LocalKummerOperators
import Definitions.hex_97.hex_84.Def_N25_LocalKummerCharacter
import Theorems.hex_59.hex_bd.Thm_ValuationSubring_exists_mem_inertiaSubgroupIn_cyclotomicCharacter_eq
import Theorems.hex_b1.hex_46.Thm_ValuationSubring_exists_mem_inertiaSubgroupIn_padicIntegers_localGaloisToGlobal_eq
import Theorems.hex_98.hex_11.Thm_ExtCitation_cycloChar_primeLocalToGlobal_eq_one_of_mem_inertia
import Theorems.hex_31.hex_3b.Thm_ExtCitation_exists_isFrobeniusAt_apply_primeLocalToGlobal
import Theorems.hex_6c.hex_3e.Thm_ValuationSubring_cycloChar_eq_unitOfCoprime_of_isFrobeniusAt
import Theorems.hex_a5.hex_a0.Thm_ExtCitation_liesOverPrime_primeLocalPlace
import Definitions.hex_13.hex_92.Def_N25_LocalFiveArithmetic
import Definitions.hex_66.hex_95.Def_N25_OrdinaryKummerFiniteFlat
import Definitions.hex_6b.hex_d7.Def_GroupCohomology_CocycleExtensionAction
import Definitions.hex_ad.hex_2b.Def_GroupCohomology_FiniteFlatCocycle
import Theorems.hex_e6.hex_3a.Thm_HopfAlgebra_exists_finiteFlat_padicInt_withConv_equiv_subquotient
import Theorems.hex_44.hex_c8.Thm_HopfAlgebra_exists_units_forall_inertia_apply_eq_of_inertiaCyclotomic_submonoid_padicInt
import Theorems.hex_e9.hex_1d.Thm_PadicAlgCl_exists_mem_inertiaSubgroupIn_apply_ne_of_forall_pow_eq_of_not_dvd_valuation
import Theorems.hex_75.hex_54.Thm_ValuationSubring_isDiscreteValuationRing_comap_fixedField_inertiaSubgroupIn
import Theorems.hex_4c.hex_5b.Thm_ValuationSubring_valuation_ratCast_eq_zpow_padicValRat
import Definitions.hex_20.hex_d4.Def_N25_LocalFiveCondition
import Definitions.hex_63.hex_26.Def_N25_RatPointModel
import Definitions.hex_72.hex_d3.Def_N25_LocalCarrier
import Theorems.hex_63.hex_de.Thm_AlgebraicGeometry_Scheme_exists_specMap_fixedField_comp_eq_of_forall_comp_eq
import Theorems.hex_8d.hex_4b.Thm_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul
import Theorems.hex_1d.hex_1d.Thm_GoodReductionJacobian_RelativeGroupLaw_coe_nsmul_eq_comp_schemeNsmul
import Theorems.hex_8e.hex_a9.Thm_AlgebraicGeometry_existsUnique_section_comp_eq_of_isFinite_of_isAlgClosed
import Definitions.hex_54.hex_95.Def_N25_LocalFiveIntegralPoints
import Definitions.hex_65.hex_80.Def_GoodReductionJacobian_RelativeGroupLawBaseChange
import Theorems.hex_09.hex_5d.Thm_HenselianLocalRing_of_isAdicComplete_maximalIdeal
import Theorems.hex_a5.hex_12.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback
import Theorems.hex_5c.hex_11.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_neronModelPropertyBundle_genericFibre_iso_of_abelianSchemePropertyBundle_of_henselianLocalRing
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Theorems.hex_c1.hex_88.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_schemeHomOverComp_eq_and_nsmul_eq_of_henselianLocalRing
import Theorems.hex_1e.hex_60.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing

set_option autoImplicit false
noncomputable section
open N25
open N25.GlobalKummer
local instance quotientVanishingPrimeSeventyOne_ifbf770 : Fact (Nat.Prime 71) := ⟨by decide⟩
local instance quotientVanishingPrimeFive_ifbf770 : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem N25.GlobalKummer.division_quotient_map_zero
    (hPhi : PhiFiveZero) (K2 : K2Rows) (hN71 : OrdinaryKummerFiniteFlat)
    (P : ↥M) (Q : J) (hQ : piEnd Q = (P : J)) :
    (groupCohomology.map (MonoidHom.id Gal) (kernelQuotient hPhi K2) 1).hom
      (groupCohomology.H1π (vRep hPhi) (divisionCocycle hPhi P Q hQ)) = 0 := by sorry
