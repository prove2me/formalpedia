-- Prove2me | Theorems.hex_7b.hex_e4.Thm_UpperTheory_V_Cu_RankFourGaloisLemmas_quad
-- name    : UpperTheory.V.Cu.RankFourGaloisLemmas.quad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:35.331023+00:00
-- url     : https://prove2.me/theorems/7be4a213-7aa1-547d-a3fd-473e2c9b02d7
-- title:
--   Rank Four Galois Lemmas: quad
-- statement:
--   The Rank Four Galois Lemmas construction uses the quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/ComplexConjugationsConjugateCaseThree.lean#L345-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/ComplexConjugationsConjugateCaseThree.lean#L345-L434

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_71.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_MkTower
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_ce.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_RedOne
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_DirGPowOne
import Definitions.hex_00.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_EltTwo
import Definitions.hex_a9.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_EltOdd
import Definitions.hex_89.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_QuadEx
import Definitions.hex_65.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_FixAb
import Definitions.hex_4f.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_FixInf
import Definitions.hex_ea.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SplittingFieldIsoQuadratic
import Definitions.hex_21.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_ExistsQuadraticGaussSum
import Definitions.hex_cc.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_OnePrimeOfTop
import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_86.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_RootVal
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_bd.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostOdd
import Definitions.hex_ec.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompIne
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_29.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_ClsIndep
import Definitions.hex_b6.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_ImgRoots
import Definitions.hex_d8.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_BigOm
import Definitions.hex_d1.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_ComplexConjugationsConjugateCaseThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Cu.RankFourGaloisLemmas.quad {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (B : ℕ) :
    ∃ (q : ℕ) (η : G ℚ Ω →* ℤˣ) (K' : IntermediateField ℚ Ω) (_ : NumberField K'), q.Prime ∧ B < q ∧ q ∉ S ∧
      IsOpen (η.ker : Set (G ℚ Ω)) ∧ K'.fixingSubgroup = η.ker ∧ Module.finrank ℚ K' = 2 ∧ IsTotallyComplex K' ∧
      discr K' = -(q : ℤ) ∧ (∀ σ : G ℚ Ω, IsCC σ → η σ = -1) ∧
      (∀ p ∈ S, ∀ A : ValuationSubring Ω, A.valuation (p : Ω) < 1 → Dec (F := ℚ) A ≤ η.ker) ∧
      (∀ A : ValuationSubring Ω, A.valuation (q : Ω) < 1 → ∃ g ∈ Ine (F := ℚ) A, η g = -1) := by sorry
