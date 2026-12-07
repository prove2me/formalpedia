-- Prove2me | Theorems.hex_6c.hex_47.Thm_GlobalTheory_T_isIrreducible_of_anisotropic_form_highestWeight
-- name    : GlobalTheory.T.isIrreducible_of_anisotropic_form_highestWeight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:09:29.895981+00:00
-- url     : https://prove2.me/theorems/6c47f23e-3ae4-583b-a34d-008217eab266
-- title:
--   T: is Irreducible of anisotropic form highest Weight
-- statement:
--   The T construction uses the is Irreducible of anisotropic form highest Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsIrreducibleOfAnisotropicFormHighestWeightStatement.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsIrreducibleOfAnisotropicFormHighestWeightStatement.lean#L25-L26

import Mathlib
import Definitions.hex_03.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleOfAnisotropicFormHighestWeight
import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_0c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActOfMemGfC
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKHwMap
import Definitions.hex_ba.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleOfAnisotropicFormHighestWeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIrreducible_of_anisotropic_form_highestWeight : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (U : Submodule ℂ V), FiniteDimensional ℂ U → ∀ (J : Type) (E : J → Module.End ℂ V) (st : J → J) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (Hw : V → Prop), (∀ j, ∀ x ∈ U, E j x ∈ U) → (∀ x ∈ U, B x x = 0 → x = 0) → (∀ j x y, B (E j x) y = B x (E (st j) y)) → (∀ j, st (st j) = j) → (∀ T : Submodule ℂ V, T ≤ U → T ≠ ⊥ → (∀ j, ∀ x ∈ T, E j x ∈ T) → ∃ x ∈ T, x ≠ 0 ∧ Hw x) → (∀ x y, x ∈ U → y ∈ U → Hw x → Hw y → x ≠ 0 → ∃ c : ℂ, y = c • x) → ∀ S : Submodule ℂ V, S ≤ U → S ≠ ⊥ → (∀ j, ∀ x ∈ S, E j x ∈ S) → S = U := by sorry
