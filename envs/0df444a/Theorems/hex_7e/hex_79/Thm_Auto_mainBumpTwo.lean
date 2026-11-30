-- Prove2me | Theorems.hex_7e.hex_79.Thm_Auto_mainBumpTwo
-- name    : Auto.mainBumpTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:36:28.342774+00:00
-- url     : https://prove2.me/theorems/7e79ebdf-b4b1-5e84-b681-d358f2593b75
-- title:
--   Auto: main Bump Two
-- statement:
--   **Lemma.**
--
--   For all $k\ge-2$,
--
--   $$
--   \|A_t(\varphi_{0,k})\|_{V_{2,J}(t\in(0,\infty);L^2)}^2
--   \le C_{\text{lem:mainbump2}}2^{-2k}J^{\alpha(n)},
--   $$
--
--   where
--
--   $$
--   C_{\text{lem:mainbump2}}
--   =C_{\text{lem:main\_aux2}}C_{\text{lem:abs\_deriv\_ft\_Tphi3\_le},2}^2.
--   $$
--
--   See also `Auto.mainBumpTwo`,
--   `Auto.mainAuxTwo`,
--   `Auto.absDerivFourierTPhiThreeLe`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4332-L4382
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4332-L4382

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.mainBumpTwo {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n) (k : ℤ)
    (hk : -2 ≤ k) :
    aux_variationBound (C_mainBumpTwo n * (2 : ℝ) ^ (-2 * k))
      (windowBasedBumpFunctions.phiZero b k) f.1 := by sorry
