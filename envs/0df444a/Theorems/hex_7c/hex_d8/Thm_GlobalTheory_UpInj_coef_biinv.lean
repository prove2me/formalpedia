-- Prove2me | Theorems.hex_7c.hex_d8.Thm_GlobalTheory_UpInj_coef_biinv
-- name    : GlobalTheory.UpInj.coef_biinv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:28:21.257777+00:00
-- url     : https://prove2.me/theorems/7cd8d9b3-0b7d-5a92-b529-0e1558e545ef
-- title:
--   Up Inj: coef biinv
-- statement:
--   The Up Inj construction uses the coef biinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfInnerEq.lean#L57-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfInnerEq.lean#L57-L75

import Mathlib
import Definitions.hex_f8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivAtOfCfEqOne
import Definitions.hex_92.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerOperatorInjectiveEigenvectorStatement
import Definitions.hex_20.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeckeRepresentativesRightTranslateIdentityStatement
import Definitions.hex_17.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumInnerEulerProductQuotientInjectiveStatement
import Definitions.hex_63.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumLocalEulerFactorHeckeOperatorsStatement
import Definitions.hex_3a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightInvariantMulEqFinprodComponentsStatement
import Definitions.hex_90.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientEquivRestrictedComponentFamiliesStatement
import Definitions.hex_09.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaPairingInvariant
import Definitions.hex_d1.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatIndexEqOneOfMem
import Definitions.hex_e6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfInnerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory GlobalTheory.UpInj
set_option maxHeartbeats 1000000

theorem GlobalTheory.UpInj.coef_biinv : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Laws R F → ∀ i t, LevFix R i t → VecNe R i t → ∀ μ 𝓕, IsCovolOne (ratL (Wc D i) (Vc D i)) μ 𝓕 → (∀ g k k', k ∈ levW R i → k' ∈ levW R i → coef R i t μ 𝓕 (k * g * k') = coef R i t μ 𝓕 g) ∧ coef R i t μ 𝓕 1 = 1 := by sorry
