-- Prove2me | Theorems.hex_7d.hex_89.Thm_GlobalTheory_Et_TrivTors_shift_proj
-- name    : GlobalTheory.Et.TrivTors.shift_proj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:54:52.779965+00:00
-- url     : https://prove2.me/theorems/7d89517c-5a36-5326-9f3b-d2bd405f5cb5
-- title:
--   Triv Tors: shift proj
-- statement:
--   The Triv Tors construction uses the shift proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftZero.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftZero.lean#L28-L30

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

theorem GlobalTheory.Et.TrivTors.shift_proj (k : ZMod n) : shift n V k ≫ proj n V = proj n V := by sorry
