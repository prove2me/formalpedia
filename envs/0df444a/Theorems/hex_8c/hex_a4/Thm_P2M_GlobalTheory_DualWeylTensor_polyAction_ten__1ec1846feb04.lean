-- Prove2me | Theorems.hex_8c.hex_a4.Thm_P2M_GlobalTheory_DualWeylTensor_polyAction_ten__1ec1846feb04
-- name    : P2M_GlobalTheory_DualWeylTensor_polyAction_ten__1ec1846feb04
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:17:12.663499+00:00
-- url     : https://prove2.me/theorems/8ca47891-6fe2-5c0d-bc41-5511ba3ced35
-- title:
--   P2 M Global Theory Dual Weyl Tensor poly Action ten  1ec1846feb04: P2 M Global Theory Dual Weyl Tensor poly Action ten  1ec1846feb04
-- statement:
--   The P2 M Global Theory Dual Weyl Tensor poly Action ten  1ec1846feb04 construction uses the P2 M Global Theory Dual Weyl Tensor poly Action ten  1ec1846feb04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeylKTypeTensorEqContragredientTranslatesSpan.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeylKTypeTensorEqContragredientTranslatesSpan.lean#L68-L74

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Definitions.hex_21.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDimUnitaryKTypeEqDualWeylModule
import Definitions.hex_8a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorWeylModuleMapsInjectiveOnPureSpan
import Definitions.hex_37.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFockSSelf
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsBranchingMapEquivariantNonzeroCommon
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_13.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylKTypeTensorEqContragredientTranslatesSpan
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open GlobalTheory.ChiGrid GlobalTheory.RowReal GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DualWeylTensor
open MvPolynomial

theorem P2M_GlobalTheory_DualWeylTensor_polyAction_ten__1ec1846feb04 {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → Formalism.BasicNotions.DomWeight n)
    (h : ι → GL (Fin n) ℂ) (f : ι → MvPolynomial (Fin n × Fin n) ℂ) :
    Formalism.L2.DIV.actP lam h (Formalism.L2.DIV.ten f) = Formalism.L2.DIV.ten fun τ => Formalism.BasicNotions.sqAct ℂ n (lam τ) (h τ) (f τ) := by sorry

alias «GlobalTheory».«DualWeylTensor».«polyAction_ten'» := P2M_GlobalTheory_DualWeylTensor_polyAction_ten__1ec1846feb04
