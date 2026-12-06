-- Prove2me | Theorems.hex_c3.hex_2d.Thm_PositivityTheory_ThKF_A_Coord_norm_eq
-- name    : PositivityTheory.ThKF.A.Coord.norm_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:13:20.523703+00:00
-- url     : https://prove2.me/theorems/c32d378a-ce51-5f2f-8d32-08cc1eb38da6
-- title:
--   Coord: norm eq
-- statement:
--   The Coord construction uses the norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/NonemptyCoord.lean#L156-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/NonemptyCoord.lean#L156-L168

import Mathlib
import Definitions.hex_48.hex_c0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsCharNe
import Definitions.hex_7b.hex_85.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_NonemptyCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.A
open scoped TensorProduct NNReal ENNReal Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Real RealInnerProductSpace Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThKF.W GlobalTheory.HeisSchA GlobalTheory.RealWeil
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open PositivityTheory.ThKF.A.Coord
variable (C : Coord F κ)

theorem PositivityTheory.ThKF.A.Coord.norm_eq {f g : SInf F κ} (h : ∫⁻ x, ‖f x‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2) :
    ‖(C.S f).toLp 2 volume‖ = ‖(C.S g).toLp 2 volume‖ := by sorry
