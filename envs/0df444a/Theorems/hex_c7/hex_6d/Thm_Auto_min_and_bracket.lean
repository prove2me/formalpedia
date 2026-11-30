-- Prove2me | Theorems.hex_c7.hex_6d.Thm_Auto_min_and_bracket
-- name    : Auto.min_and_bracket
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:15:46.156195+00:00
-- url     : https://prove2.me/theorems/c76d12f8-26d4-4220-9329-545443289dc8
-- title:
--   Auto: min and bracket
-- statement:
--   **Lemma.**
--
--   Let $N\ge 1$ be an integer, then
--
--   $$
--   \min(1, |x|^{-N})\le 2^N   \langle x\rangle^{N}\, .
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4019-L4039
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4019-L4039

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.min_and_bracket (N : ℕ) (_hN : 1 ≤ N) (x : ℝ) :
    min 1 (|x|⁻¹ ^ N) ≤ (2 : ℝ) ^ N * (bracketBump x) ^ N := by sorry
