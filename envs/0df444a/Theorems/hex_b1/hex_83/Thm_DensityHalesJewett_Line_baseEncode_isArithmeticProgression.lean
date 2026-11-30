-- Prove2me | Theorems.hex_b1.hex_83.Thm_DensityHalesJewett_Line_baseEncode_isArithmeticProgression
-- name    : DensityHalesJewett.Line.baseEncode_isArithmeticProgression
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:00.348953+00:00
-- url     : https://prove2.me/theorems/b1835be9-8477-559f-8b10-79c0b8803a76
-- title:
--   Line: base Encode is Arithmetic Progression
-- statement:
--   A base-encoded combinatorial line is a nonconstant arithmetic progression.  The encoding is
--   mathlib's `finFunctionFinEquiv`, which reads a word as the base-`k` digits of a natural number.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Szemeredi.lean#L57-L78
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Szemeredi.lean#L57-L78

module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.Line

theorem DensityHalesJewett.Line.baseEncode_isArithmeticProgression {k m : ℕ} (hk : 1 ≤ k)
    (l : Combinatorics.Line (Fin k) (Fin m)) :
    ∃ P : Combinatorics.ArithmeticProgression ℕ k,
      ∀ a, P.term a = (finFunctionFinEquiv (l a) : ℕ) := by sorry
