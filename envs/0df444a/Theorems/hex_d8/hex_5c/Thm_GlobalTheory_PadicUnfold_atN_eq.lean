-- Prove2me | Theorems.hex_d8.hex_5c.Thm_GlobalTheory_PadicUnfold_atN_eq
-- name    : GlobalTheory.PadicUnfold.atN_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:23:09.407698+00:00
-- url     : https://prove2.me/theorems/d85c3fcb-51e5-5411-a0a1-e2137f24e616
-- title:
--   Padic Unfold: at N eq
-- statement:
--   The Padic Unfold construction uses the at N eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnfoldingAffineLinearMapAddEqAddFrM.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnfoldingAffineLinearMapAddEqAddFrM.lean#L41-L42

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

theorem GlobalTheory.PadicUnfold.atN_eq {k : Type} [CommRing k] {N : ℕ} (v : Fin N → k) (l : Fin N) : Loc.atN v l.1 = v l := by sorry
