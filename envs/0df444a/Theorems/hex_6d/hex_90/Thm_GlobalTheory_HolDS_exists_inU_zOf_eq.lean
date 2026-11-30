-- Prove2me | Theorems.hex_6d.hex_90.Thm_GlobalTheory_HolDS_exists_inU_zOf_eq
-- name    : GlobalTheory.HolDS.exists_inU_zOf_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:01:58.649055+00:00
-- url     : https://prove2.me/theorems/6d900398-732d-5a66-899c-a48848676da1
-- title:
--   Hol DS: exists in U z Of eq
-- statement:
--   The Hol DS construction uses the exists in U z Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PosDefOneSubOfSumSqLt.lean#L46-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PosDefOneSubOfSumSqLt.lean#L46-L69

import Mathlib
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
import Definitions.hex_04.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PosDefOneSubOfSumSqLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.HolDS Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open scoped ComplexOrder MatrixOrder
open GlobalTheory GlobalTheory.HolDS

theorem GlobalTheory.HolDS.exists_inU_zOf_eq {p q : ℕ} (Z : Fin p × Fin q → ℂ) (h : ∑ i, ∑ j, ‖Z (i, j)‖ ^ 2 < 1) :
    ∃ x : Mat p q, InU x ∧ zOf x = Z := by sorry
