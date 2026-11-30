-- Prove2me | Theorems.hex_87.hex_41.Thm_GlobalTheory_adjoin_range_GL_eq_top
-- name    : GlobalTheory.adjoin_range_GL_eq_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:48:42.480612+00:00
-- url     : https://prove2.me/theorems/874143db-c015-5cff-9dff-be0e01ce333c
-- title:
--   Global Theory: adjoin range GL eq top
-- statement:
--   The Global Theory construction uses the adjoin range GL eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdjoinRangeGLEqTopMatrix.lean#L7-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdjoinRangeGLEqTopMatrix.lean#L7-L40

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_bb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinRangeGLEqTopMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory

theorem GlobalTheory.adjoin_range_GL_eq_top (R : Type) [CommRing R] (n : ℕ) :
    Algebra.adjoin R ((fun x : GL (Fin n) R => (x : Matrix (Fin n) (Fin n) R)) '' Set.univ) = ⊤ := by sorry
