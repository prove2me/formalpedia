-- Prove2me | Theorems.hex_d6.hex_d4.Thm_GlobalTheory_PadicUnfold_chArg_add
-- name    : GlobalTheory.PadicUnfold.chArg_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:23:21.07773+00:00
-- url     : https://prove2.me/theorems/d6d4ff1f-e71e-5904-9e8f-16911b932d85
-- title:
--   Padic Unfold: ch Arg add
-- statement:
--   The Padic Unfold construction uses the ch Arg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnfoldingAffineLinearMapAddEqAddFrM.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnfoldingAffineLinearMapAddEqAddFrM.lean#L67-L73

import Mathlib
import Definitions.hex_44.hex_25.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_UnfoldedLatticeData
import Definitions.hex_8a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingAffineLinearMapAddEqAddFrM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PadicUnfold
open Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.UnfoldedLatticeData
variable {g : ℕ} [Fact g.Prime]
variable {k : Type} [CommRing k] {n' c' n c : ℕ}

theorem GlobalTheory.PadicUnfold.chArg_add (x y : (Fin (n' + c') → k) →ₗ[k] (Fin (n + c) → k)) :
    Loc.chArg (x + y) = Loc.chArg x + Loc.chArg y := by sorry
