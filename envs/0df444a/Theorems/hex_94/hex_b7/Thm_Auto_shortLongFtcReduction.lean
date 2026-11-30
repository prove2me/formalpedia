-- Prove2me | Theorems.hex_94.hex_b7.Thm_Auto_shortLongFtcReduction
-- name    : Auto.shortLongFtcReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:34:59.767522+00:00
-- url     : https://prove2.me/theorems/94b733f7-9ee5-51ee-bcf0-24343e050cdd
-- title:
--   Auto: short Long Ftc Reduction
-- statement:
--   **Lemma (Long and short variation).**
--
--   Let $J\ge 1$ and $\phi$ a Schwartz function.
--   Assume that the function $T\phi(s) = (s \phi(s))'$ satisfies (`main_aux1_supp`) and
--   (`auto:main-auxiliary-one-Fourier-derivative-assumption`).
--   Suppose that $A\in (0,\infty)$ is such that
--
--   $$
--   \|A_{t}(\phi)\|^2_{V_{2,J}(t\in 2^\mathbb{Z}; L^2)} \le A
--   $$
--
--   Then
--
--   $$
--   \|A_{t}(\phi)\|_{V_{2,J}(t\in (0,\infty); L^2)}^2 \le 2^4 C_{\text{lem:main\_aux1}} J^{\alpha(n)} +
--   2A.
--   $$
--
--   See also `Auto.mainAuxOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1926-L1936
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1926-L1936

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

theorem Auto.shortLongFtcReduction {n : ℕ} (hn : 2 ≤ n) (phi : SchwartzMap ℝ ℝ)
    (hTphi : aux_mainAuxiliaryFourierHypotheses
      (Auto.aux_T (fun x : ℝ ↦ phi x)))
    (f : ReductionNormalizedTuple n) (J : ℕ) (hJ : 0 < J) (A : ℝ)
    (hApos : 0 < A) (hA : aux_dyadicVariationBound A (fun x ↦ phi x) f.1) :
    aux_variationBound (16 * C_mainAuxOne n + 2 * A) (fun x ↦ phi x) f.1 := by sorry
