-- Prove2me | Theorems.hex_c1.hex_7a.Thm_Combinatorics_ArithmeticProgression_exists_many_of_density_nat
-- name    : Combinatorics.ArithmeticProgression.exists_many_of_density_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:12.082882+00:00
-- url     : https://prove2.me/theorems/c17aa454-e3bf-572c-bab1-3460144c694d
-- title:
--   Arithmetic Progression: exists many of density nat
-- statement:
--   Varnavides' supersaturation consequence of Szemerédi's theorem: a dense subset of
--   `range n` contains a positive proportion of all pairs parametrizing `k`-term arithmetic
--   progressions.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L296-L338
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L296-L338

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression

theorem Combinatorics.ArithmeticProgression.exists_many_of_density_nat (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : supersaturationBound k δ ≤ n) (A : Finset ℕ)
    (hAn : A ⊆ range n) (hA : δ * n ≤ #A) :
    supersaturationConstant k δ * n ^ 2 ≤ #(containedProgressions k n A) := by sorry
