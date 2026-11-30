-- Prove2me | Theorems.hex_a1.hex_9e.Thm_Auto_leftBumpOne
-- name    : Auto.leftBumpOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:14:32.780897+00:00
-- url     : https://prove2.me/theorems/a19e43bc-1d8b-5be5-9f21-fca8f7d086f7
-- title:
--   Auto: left Bump One
-- statement:
--   **Lemma.**
--
--   Let $\gamma=\frac12$. For every $k\le -1$,
--
--   $$
--   \|A_{t}(\varphi_{2,k})\|_{V_{2,J}(t\in(0,\infty);L^2)}^2  \le C_{\text{lem:leftbump1}} 2^{\gamma k}
--   J^{\alpha(n)},
--   $$
--
--   where  $C_{\text{lem:leftbump1}}
--   =2^7C_{\text{lem:leftbump1\_short1}}^{1/2}C_{\text{lem:leftbump1\_short2}}^{1/2}
--   +2C_{\text{lem:leftbump1\_long}}$.
--
--   See also `Auto.leftBumpOne`,
--   `Auto.leftBumpOneShortOne`,
--   `Auto.leftBumpOneShortTwo`,
--   `Auto.leftBumpOneLong`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11188-L11193
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11188-L11193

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

theorem Auto.leftBumpOne {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n) (k : ℤ)
    (hk : k ≤ -1) :
    aux_variationBound (C_leftBumpOne n * Real.rpow 2 ((k : ℝ) / 2))
      (windowBasedBumpFunctions.phiTwo b k) f.1 := by sorry
