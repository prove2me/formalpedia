-- Prove2me | Theorems.hex_c4.hex_36.Thm_GlobalTheory_PadicUnfold_chArg_eq
-- name    : GlobalTheory.PadicUnfold.chArg_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:49:45.927623+00:00
-- url     : https://prove2.me/theorems/c43615e0-cde7-5b4c-8bfc-694402a18eea
-- title:
--   Padic Unfold: ch Arg eq
-- statement:
--   The Padic Unfold construction uses the ch Arg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnfoldingAffineLinearMapAddEqAddFrM.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnfoldingAffineLinearMapAddEqAddFrM.lean#L75-L82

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

theorem GlobalTheory.PadicUnfold.chArg_eq (x : (Fin (n' + (c + 1)) → k) →ₗ[k] (Fin (n + c) → k)) :
    Loc.chArg x = ∑ i : Fin c,
      x (Pi.single ⟨n' + i.1 + 1, by omega⟩ 1) ⟨n + i.1, by omega⟩ := by sorry
