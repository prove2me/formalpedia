-- Prove2me | Theorems.hex_c5.hex_e9.Thm_GlobalTheory_PadicUnfold_Period_periodXX1_add_smul
-- name    : GlobalTheory.PadicUnfold.Period.periodXX1_add_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:23:12.457494+00:00
-- url     : https://prove2.me/theorems/c5e95869-9c30-5e6d-9121-9689fc44cfe7
-- title:
--   Period: period XX1 add smul
-- statement:
--   The Period construction uses the period XX1 add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumModGPeriodValues.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumModGPeriodValues.lean#L22-L33

import Mathlib
import Definitions.hex_8a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingAffineLinearMapAddEqAddFrM
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumModGPeriodValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PadicUnfold GlobalTheory.PadicUnfold.Period
open Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.UnfoldedLatticeData

theorem GlobalTheory.PadicUnfold.Period.periodXX1_add_smul {k : Type} [CommRing k] {n' c' n c : ℕ} (a : k)
    (x y : (Fin n' → k) →ₗ[k] (Fin n → k)) (t : Loc.FC n' c' n c → k) :
    Loc.xx1 (x + a • y) t = Loc.xx1 x t + a • extZero c' c y := by sorry
