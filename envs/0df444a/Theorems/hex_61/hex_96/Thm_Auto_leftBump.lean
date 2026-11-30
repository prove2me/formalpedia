-- Prove2me | Theorems.hex_61.hex_96.Thm_Auto_leftBump
-- name    : Auto.leftBump
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:22.328596+00:00
-- url     : https://prove2.me/theorems/61962505-6b7d-4475-89bd-d2a152a95fd3
-- title:
--   Auto: left Bump
-- statement:
--   **Lemma.**
--
--   For every $k\le-1$,
--
--   $$
--   \|A_t(\varphi_{1,k})\|_{V_{2,J}(t\in(0,\infty);L^2)}^2
--   \le C_{\text{lem:leftbump}}2^{2k}J^{\alpha(n)},
--   $$
--
--   where
--
--   $$
--   C_{\text{lem:leftbump}}
--   =C_{\text{lem:main\_aux2}}(2^{14}C_{\text{Universal pair}})^2.
--   $$
--
--   See also `Auto.leftBump`,
--   `Auto.mainAuxTwo`,
--   `Auto.uniPair`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4662-L4723
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4662-L4723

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

theorem Auto.leftBump {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n) (k : ℤ)
    (hk : k ≤ -1) :
    aux_variationBound (C_leftBump n * (2 : ℝ) ^ (2 * k))
      (windowBasedBumpFunctions.phiOne b k) f.1 := by sorry
