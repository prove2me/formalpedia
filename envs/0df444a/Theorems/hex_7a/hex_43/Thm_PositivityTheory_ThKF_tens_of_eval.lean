-- Prove2me | Theorems.hex_7a.hex_43.Thm_PositivityTheory_ThKF_tens_of_eval
-- name    : PositivityTheory.ThKF.tens_of_eval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:52.087601+00:00
-- url     : https://prove2.me/theorems/7a43860c-5721-5b00-8cba-3f0f3f09a891
-- title:
--   Th KF: tens of eval
-- statement:
--   The Th KF construction uses the tens of eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/TensOfEval.lean#L36-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/TensOfEval.lean#L36-L53

import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical

theorem PositivityTheory.ThKF.tens_of_eval {ι : Type} [Fintype ι] {Y : ι → Type} [∀ v, Nonempty (Y v)] {A : Type} [AddCommGroup A] [Module ℂ A] {m : ℕ}
    (c : Fin m → ℂ) (a : Fin m → A) (φ : Fin m → ∀ v, Y v → ℂ)
    (h : ∀ y : ∀ v, Y v, ∑ i, (c i * ∏ v, φ i v (y v)) • a i = 0) :
    ∑ i, c i • a i ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ fun v => φ i v) = 0 := by sorry
