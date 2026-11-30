-- Prove2me | Theorems.hex_74.hex_ee.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_wedge_anticomm
-- name    : GlobalTheory.TorsionForm.Pullback.Tensorial.wedge_anticomm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:50:01.634369+00:00
-- url     : https://prove2.me/theorems/74ee6dea-157c-4bba-bb76-574c561c1d76
-- title:
--   Tensorial: wedge anticomm
-- statement:
--   The Tensorial construction uses the wedge anticomm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L43-L48

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.Tensorial

theorem GlobalTheory.TorsionForm.Pullback.Tensorial.wedge_anticomm {m : ℕ} (i j : Fin m) (w : Ext m) :
    wedge i (wedge j w) = -wedge j (wedge i w) := by sorry
