-- Prove2me | Theorems.hex_95.hex_7c.Thm_GlobalTheory_TorsionForm_Pullback_wedge_anticomm
-- name    : GlobalTheory.TorsionForm.Pullback.wedge_anticomm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:57:01.892132+00:00
-- url     : https://prove2.me/theorems/957c989a-c36a-4765-bd4f-06f028e85175
-- title:
--   Pullback: wedge anticomm
-- statement:
--   The Pullback construction uses the wedge anticomm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeWedgeOfLt.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeWedgeOfLt.lean#L36-L42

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

theorem GlobalTheory.TorsionForm.Pullback.wedge_anticomm : ∀ {m : ℕ} (i k : Fin m) (w : Ext m), wedge i (wedge k w) = -wedge k (wedge i w) := by sorry
