-- Prove2me | Theorems.hex_86.hex_9b.Thm_Auto_mainBumpOne
-- name    : Auto.mainBumpOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:06:14.848705+00:00
-- url     : https://prove2.me/theorems/869b0365-fba9-50b3-a61a-7303d38a22e1
-- title:
--   Auto: main Bump One
-- statement:
--   **Lemma.**
--
--   Let $J\ge1$. Then
--
--   $$
--   \|A_t(\phi_0)\|_{V_{2,J}(t\in(0,\infty);L^2)}^2
--   \le C_{\text{lem:mainbump1}}J^{\alpha(n)},
--   $$
--
--   where
--
--   $$
--   C_{\text{lem:mainbump1}}
--   =2^4(3C_{\text{Universal pair}})^2C_{\text{lem:main\_aux1}}
--   +2C_{\text{lem:mainbump1\_long}}.
--   $$
--
--   See also `Auto.mainBumpOne`,
--   `Auto.uniPair`,
--   `Auto.mainAuxOne`,
--   `Auto.mainBumpOneLong`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3617-L3678
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3617-L3678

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

theorem Auto.mainBumpOne {n : ℕ} (hn : 2 ≤ n)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (f : ReductionNormalizedTuple n) :
    aux_variationBound (C_mainBumpOne n) (fun x ↦ phi0 x) f.1 := by sorry
