-- Prove2me | Theorems.hex_97.hex_89.Thm_Auto_thetaDecay
-- name    : Auto.thetaDecay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:18:10.387109+00:00
-- url     : https://prove2.me/theorems/9789cc6b-d57d-5a16-8e81-0f2a831ec91f
-- title:
--   Auto: theta Decay
-- statement:
--   **Lemma.**
--
--   Let $1\le N\le3$. Then
--
--   $$
--   |\theta(u)|\le C_{\text{lem:theta\_decay},N}\langle u\rangle^N,
--   $$
--
--   where
--
--   $$
--   C_{\text{lem:theta\_decay},N}=2^{2N+2}C_{\text{Universal pair}}.
--   $$
--
--   See also `Auto.thetaDecay`,
--   `Auto.uniPair`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1938-L2007
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1938-L2007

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

theorem Auto.thetaDecay (b : windowBasedBumpFunctions) (N : ℕ)
    (hN_one : 1 ≤ N) (hN_three : N ≤ 3) :
    ∀ u : ℝ, |windowBasedBumpFunctions.theta b u| ≤
      C_thetaDecay N * bracketBump u ^ N := by sorry
