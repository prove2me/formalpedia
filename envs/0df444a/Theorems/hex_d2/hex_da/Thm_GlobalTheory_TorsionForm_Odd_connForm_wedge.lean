-- Prove2me | Theorems.hex_d2.hex_da.Thm_GlobalTheory_TorsionForm_Odd_connForm_wedge
-- name    : GlobalTheory.TorsionForm.Odd.connForm_wedge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:35:26.300497+00:00
-- url     : https://prove2.me/theorems/d2da1780-87d6-4db6-80d8-f9593ccb897f
-- title:
--   Odd: conn Form wedge
-- statement:
--   The Odd construction uses the conn Form wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L99-L103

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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Odd.connForm_wedge (τ : E → Matrix (Fin g) (Fin g) ℂ) (b v : E) (k : Fin (n + n))
    (w : Ext (n + n + g)) :
    connForm τ b v (wedge (k.castAdd g) w) = wedge (k.castAdd g) (connForm τ b v w) := by sorry
