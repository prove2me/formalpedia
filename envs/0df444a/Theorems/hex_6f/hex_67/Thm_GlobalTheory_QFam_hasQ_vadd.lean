-- Prove2me | Theorems.hex_6f.hex_67.Thm_GlobalTheory_QFam_hasQ_vadd
-- name    : GlobalTheory.QFam.hasQ_vadd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:29.205562+00:00
-- url     : https://prove2.me/theorems/6f67e138-d7ed-4fd5-8694-897a87a3d3b7
-- title:
--   QFam: has Q vadd
-- statement:
--   The QFam construction uses the has Q vadd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasQVadd.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasQVadd.lean#L9-L24

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_05.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQVadd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam
open GlobalTheory GlobalTheory.QFam

theorem GlobalTheory.QFam.hasQ_vadd : ∀ (N : ℕ) (f : ℍ → ℂ) (a : ℕ → ℂ) (b : ℝ), HasQ N f a →
    HasQ N (fun τ => f (b +ᵥ τ))
      (fun n => a n * Complex.exp (2 * Real.pi * Complex.I * n * b / N)) := by sorry
