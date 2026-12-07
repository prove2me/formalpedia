-- Prove2me | Theorems.hex_75.hex_4e.Thm_PositivityTheory_ThKF_exists_enlarge
-- name    : PositivityTheory.ThKF.exists_enlarge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:11:47.346189+00:00
-- url     : https://prove2.me/theorems/754ede55-3498-52a4-8fdf-385a8ad4aa35
-- title:
--   Th KF: exists enlarge
-- statement:
--   The Th KF construction uses the exists enlarge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsEnlarge.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsEnlarge.lean#L12-L38

import Definitions.hex_2c.hex_6a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Factor
import Definitions.hex_6b.hex_97.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsEnlarge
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG
open scoped Classical

theorem PositivityTheory.ThKF.exists_enlarge {α : Type} {Q : α → Type} [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)] (z : ∀ v, Q v)
    {T T' : Finset α} (h : T ⊆ T') : ∃ L : PiTensorProduct ℂ (fun v : T => Q v) →ₗ[ℂ] PiTensorProduct ℂ (fun v : T' => Q v),
      ∀ y : ∀ v, Q v, (∀ v ∉ T, y v = z v) →
        L (PiTensorProduct.tprod ℂ fun v : T => y v) = PiTensorProduct.tprod ℂ fun v : T' => y v := by sorry
