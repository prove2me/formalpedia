-- Prove2me | Theorems.hex_98.hex_9d.Thm_GlobalTheory_PadicUnfold_eN_eq
-- name    : GlobalTheory.PadicUnfold.eN_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:23:24.126631+00:00
-- url     : https://prove2.me/theorems/989d030a-a7ac-5897-9283-51de28e1fec3
-- title:
--   Padic Unfold: e N eq
-- statement:
--   The Padic Unfold construction uses the e N eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnfoldingAffineLinearMapAddEqAddFrM.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnfoldingAffineLinearMapAddEqAddFrM.lean#L37-L39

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

theorem GlobalTheory.PadicUnfold.eN_eq {k : Type} [CommRing k] {N : ℕ} (s : Fin N) : Loc.eN k N s.1 = Pi.single s 1 := by sorry
