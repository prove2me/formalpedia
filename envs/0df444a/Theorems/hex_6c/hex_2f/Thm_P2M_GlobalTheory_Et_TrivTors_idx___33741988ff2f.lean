-- Prove2me | Theorems.hex_6c.hex_2f.Thm_P2M_GlobalTheory_Et_TrivTors_idx___33741988ff2f
-- name    : P2M_GlobalTheory_Et_TrivTors_idx___33741988ff2f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:21:58.025307+00:00
-- url     : https://prove2.me/theorems/6c2f4e93-edb3-4bf2-9dfa-57a40578a1f1
-- title:
--   P2 M Global Theory Et Triv Tors idx   33741988ff2f: P2 M Global Theory Et Triv Tors idx   33741988ff2f
-- statement:
--   The P2 M Global Theory Et Triv Tors idx   33741988ff2f construction uses the P2 M Global Theory Et Triv Tors idx   33741988ff2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftZero.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftZero.lean#L33-L38

import Mathlib
import Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.TrivTors
variable {n : ℕ} {V : Scheme.{0}}

theorem P2M_GlobalTheory_Et_TrivTors_idx___33741988ff2f (h : ZMod n) (x : V) : idx n V ((Sigma.ι (fun _ : ZMod n => V) h).base x) = h := by sorry

alias «GlobalTheory».«Et».«TrivTors».«idx_ι» := P2M_GlobalTheory_Et_TrivTors_idx___33741988ff2f
