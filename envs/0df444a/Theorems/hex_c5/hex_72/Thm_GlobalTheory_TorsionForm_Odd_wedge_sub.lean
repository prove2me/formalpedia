-- Prove2me | Theorems.hex_c5.hex_72.Thm_GlobalTheory_TorsionForm_Odd_wedge_sub
-- name    : GlobalTheory.TorsionForm.Odd.wedge_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:35:29.468285+00:00
-- url     : https://prove2.me/theorems/c5722dd4-0d8b-453f-bc29-514d22a0f107
-- title:
--   Odd: wedge sub
-- statement:
--   The Odd construction uses the wedge sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L62-L63

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm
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
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Odd

theorem GlobalTheory.TorsionForm.Odd.wedge_sub {m : ℕ} (i : Fin m) (w w' : Ext m) : wedge i (w - w') = wedge i w - wedge i w' := by sorry
