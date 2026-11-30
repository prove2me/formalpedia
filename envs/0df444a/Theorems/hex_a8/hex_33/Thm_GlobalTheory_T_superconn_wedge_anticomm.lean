-- Prove2me | Theorems.hex_a8.hex_33.Thm_GlobalTheory_T_superconn_wedge_anticomm
-- name    : GlobalTheory.T.superconn_wedge_anticomm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:33:11.094523+00:00
-- url     : https://prove2.me/theorems/a833203c-d4b0-4354-baf7-e75df1d4b15e
-- title:
--   T: superconn wedge anticomm
-- statement:
--   The T construction uses the superconn wedge anticomm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticommStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticommStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm
import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_26.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticommStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.superconn_wedge_anticomm : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (k : Fin (n + n)) {σ : Pt E g → Ext (n + n + g)} {P : Pt E g}, DifferentiableAt ℝ σ P → superconn τ h β u (fun Q => wedge (k.castAdd g) (σ Q)) P = -wedge (k.castAdd g) (superconn τ h β u σ P) := by sorry
