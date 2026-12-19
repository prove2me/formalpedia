-- Prove2me | Theorems.hex_65.hex_50.Thm_UpperTheory_Gal_TypesAndIwahori_ne_nu_one_of_char
-- name    : UpperTheory.Gal.TypesAndIwahori.ne_nu_one_of_char
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:05:00.85248+00:00
-- url     : https://prove2.me/theorems/6550669e-9a06-5b17-84e0-4856dd2c1770
-- title:
--   Types And Iwahori: ne nu one of char
-- statement:
--   The Types And Iwahori construction uses the ne nu one of char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/UnlLoc.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/UnlLoc.lean#L25-L33

import Mathlib
import Definitions.hex_84.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_JacProd
import Definitions.hex_45.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_SuppOfTypeOf
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalFactorOfSphericalSubquotient
import Definitions.hex_72.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalSegmentRepLengthOneUnramified
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_b3.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GenericUnlinkedGL_7c69bd7ad8e4964f
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_fa.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_DeterminantVector
import Definitions.hex_19.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_UnlLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TypesAndIwahori
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.Gal.TypesAndIwahori.ne_nu_one_of_char {x : IrrGL k} (hx : x.IsUnramChar) : x ≠ x.nu 1 := by sorry
