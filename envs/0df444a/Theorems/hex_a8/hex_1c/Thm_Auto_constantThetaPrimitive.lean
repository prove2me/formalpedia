-- Prove2me | Theorems.hex_a8.hex_1c.Thm_Auto_constantThetaPrimitive
-- name    : Auto.constantThetaPrimitive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:09:54.908435+00:00
-- url     : https://prove2.me/theorems/a81c1fb5-c783-5aa7-9413-146967e81a3c
-- title:
--   Auto: constant Theta Primitive
-- statement:
--   **Lemma (constant $C_{\text{lem:theta\_prim},N}$).**
--
--   For $2\le N<N_{\text{Universal pair}}$,
--
--   $$
--   C_{\text{lem:theta\_prim},N}\le2^{5N+21}.
--   $$
--
--   In particular,
--
--   $$
--   C_{\text{lem:theta\_prim},2}\le2^{31}.
--   $$
--
--   See also `Auto.thetaPrimitive`,
--   `Auto.uniPair`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4371-L4378
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4371-L4378

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.constantThetaPrimitive (N : ℕ) (hN_two : 2 ≤ N) (hN_uni : N < N_uniPair) :
    C_thetaPrimitive N ≤ (2 : ℝ) ^ (5 * N + 21) ∧
    C_thetaPrimitive 2 ≤ (2 : ℝ) ^ 31 := by sorry
