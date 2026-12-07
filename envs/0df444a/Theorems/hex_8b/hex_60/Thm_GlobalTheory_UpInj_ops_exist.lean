-- Prove2me | Theorems.hex_8b.hex_60.Thm_GlobalTheory_UpInj_ops_exist
-- name    : GlobalTheory.UpInj.ops_exist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:07.352582+00:00
-- url     : https://prove2.me/theorems/8b609363-f7a2-5c49-b20b-f23d0aaff500
-- title:
--   Up Inj: ops exist
-- statement:
--   The Up Inj construction uses the ops exist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfInnerEq.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfInnerEq.lean#L23-L34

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

theorem GlobalTheory.UpInj.ops_exist : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m), TransLaws R i → ∃ B : GfC (Wc D i) → ((R.HW i (sg0 D A)).H →L[ℂ] (R.HW i (sg0 D A)).H), (∀ (γ : GfC (Wc D i)) x y, trPair R i (γ : GA D (Wc D i)) x y = ⟪x, B γ y⟫_ℂ) ∧ (∀ γ, ‖B γ‖ ≤ 1) ∧ B 1 = 1 ∧ ∀ γ k, k ∈ GlobalTheory.UpInj.KR R i → B (γ * k) = B γ := by sorry
