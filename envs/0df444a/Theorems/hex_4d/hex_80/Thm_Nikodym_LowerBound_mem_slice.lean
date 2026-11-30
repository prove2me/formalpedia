-- Prove2me | Theorems.hex_4d.hex_80.Thm_Nikodym_LowerBound_mem_slice
-- name    : Nikodym.LowerBound.mem_slice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:34.973791+00:00
-- url     : https://prove2.me/theorems/4d803e54-4189-59d9-ad22-6b8fb9b0ebab
-- title:
--   Lower Bound: mem slice
-- statement:
--   Blueprint A03: membership in a slice.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L145-L147
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L145-L147

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
variable {N : ℕ}

theorem Nikodym.LowerBound.mem_slice {S : Set (Fin (N + 1) → ℕ)} {j : ℕ} {a : Fin N → ℕ} :
    a ∈ slice S j ↔ Fin.snoc a j ∈ S := by sorry
