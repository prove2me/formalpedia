-- Prove2me | Theorems.hex_b2.hex_c6.Thm_GlobalTheory_TorsionForm_Pullback_wedge_wedge_of_lt
-- name    : GlobalTheory.TorsionForm.Pullback.wedge_wedge_of_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:58.508117+00:00
-- url     : https://prove2.me/theorems/b2c697b2-16e7-4d6a-a001-40afb5ccbdfa
-- title:
--   Pullback: wedge wedge of lt
-- statement:
--   The Pullback construction uses the wedge wedge of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeWedgeOfLt.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeWedgeOfLt.lean#L27-L34

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback

theorem GlobalTheory.TorsionForm.Pullback.wedge_wedge_of_lt {m : ℕ} {i k : Fin m} (hik : i < k) (w : Ext m) :
    wedge i (wedge k w) = -wedge k (wedge i w) := by sorry
