-- Prove2me | Theorems.hex_da.hex_1b.Thm_Auto_leftBumpOneLong
-- name    : Auto.leftBumpOneLong
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:13:05.063695+00:00
-- url     : https://prove2.me/theorems/da1b277f-ed16-4da3-b982-e9595e788b35
-- title:
--   Auto: left Bump One Long
-- statement:
--   **Lemma.**
--
--   Let $\gamma=\frac12$. For every $k\le-1$,
--
--   $$
--   \|A_t(\varphi_{4,k})\|_{V_{2,J}(t\in2^\mathbb Z;L^2)}^2
--   \le C_{\text{lem:leftbump1\_long}}2^{\gamma k}J^{\alpha(n)},
--   $$
--
--   where
--
--   $$
--   C_{\text{lem:leftbump1\_long}}
--   =2^6C_{\text{induct positive terms - reduction variant, Whitney}}
--   C_{\text{lem:theta\_prim},2}^2.
--   $$
--
--   See also `Auto.leftBumpOneLong`,
--   `Auto.inductPositiveTermsReductionWhitney`,
--   `Auto.thetaPrimitive`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9352-L9390
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9352-L9390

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

theorem Auto.leftBumpOneLong {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n) (k : ℤ)
    (hk : k ≤ -1) :
    aux_dyadicVariationBound (C_leftBumpOneLong n * Real.rpow 2 ((k : ℝ) / 2))
      (windowBasedBumpFunctions.phiFour b k) f.1 := by sorry
