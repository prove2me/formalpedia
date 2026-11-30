-- Prove2me | Theorems.hex_b9.hex_bb.Thm_Auto_constantThetaDecay
-- name    : Auto.constantThetaDecay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:39:50.059656+00:00
-- url     : https://prove2.me/theorems/b9bb72cb-c62f-4427-8469-587b797658bf
-- title:
--   Auto: constant Theta Decay
-- statement:
--   **Lemma (constant $C_{\text{lem:theta\_decay},N}$).**
--
--   For $1\le N\le3$,
--
--   $$
--   C_{\text{lem:theta\_decay},N}\le2^{2N+17}.
--   $$
--
--   See also `Auto.thetaDecay`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2020-L2024
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2020-L2024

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

theorem Auto.constantThetaDecay (N : ℕ) (hN_one : 1 ≤ N) (hN_three : N ≤ 3) :
    C_thetaDecay N ≤ (2 : ℝ) ^ (2 * N + 17) := by sorry
