-- Prove2me | Theorems.hex_98.hex_c6.Thm_collatz_mod6561_deep_1640_reaches_from_smaller_6014
-- name    : collatz_mod6561_deep_1640_reaches_from_smaller_6014
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T20:04:46.469622+00:00
-- url     : https://prove2.me/theorems/98c673d6-ccc4-5a31-9e75-53f45331f05a
-- title:
--   A smaller 6014-class predecessor for the deep 1640-class Collatz cylinder
-- statement:
--   If $3^{31}$ divides $4n+1$, then $n$ is in residue $1640$ modulo $6561$ and has a positive strictly smaller ordinary Collatz predecessor in residue $6014$ modulo $6561$, at exactly 59 steps.
-- source:
--   An additional smaller-target connection for the residual at https://prove2.me/theorems/eb3c65e7-a4dd-57f0-be5f-4b184ee51db7.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate

theorem collatz_mod6561_deep_1640_reaches_from_smaller_6014 (n : ℕ) (h : 3^31∣4*n+1) :
    ∃ k : ℕ, 0<k ∧ k<n ∧ k%6561=6014 ∧ collatzStep^[59] k=n := by sorry
