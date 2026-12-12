-- Prove2me | Theorems.hex_7d.hex_b8.Thm_HKOT23_FiniteSampler_special_unitary_phase_lift
-- name    : HKOT23.FiniteSampler.special_unitary_phase_lift
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:29:27.416421+00:00
-- url     : https://prove2.me/theorems/7db842de-8b72-56dc-9ce6-3f47f189beff
-- title:
--   Phase normalization of a finite unitary
-- statement:
--   On a nonempty finite index type every unitary can be multiplied by a scalar of modulus one to obtain determinant one. Balanced moments are insensitive to this normalization.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix
open scoped ComplexConjugate

theorem HKOT23.FiniteSampler.special_unitary_phase_lift {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (U : Matrix.unitaryGroup I ℂ) :
    ∃ (z : ℂ) (V : Matrix.specialUnitaryGroup I ℂ), z*star z=1 ∧ V.val=z • U.val := by sorry
