-- Prove2me | Theorems.hex_d2.hex_6e.Thm_Auto_mainAuxTwo
-- name    : Auto.mainAuxTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:28.048266+00:00
-- url     : https://prove2.me/theorems/d26e9059-4b37-41e9-a1f5-d6bd509d0c0b
-- title:
--   Auto: main Aux Two
-- statement:
--   **Lemma.**
--
--   Let $\psi$ satisfy (`main_aux1_supp`) and (`auto:main-auxiliary-one-Fourier-derivative-assumption`).
--   Assume also that
--
--   $$
--   |\widehat{T\psi}^{(m)}(\xi)|\le1,
--   \qquad
--   m\in[3),
--   \quad
--   \xi\in\mathbb{R}.
--   $$
--
--   Then
--
--   $$
--   \|A_t(\psi)\|_{V_{2,J}(t\in(0,\infty);L^2)}^2
--   \le C_{\text{lem:main\_aux2}}J^{\alpha(n)},
--   $$
--
--   where $C_{\text{lem:main\_aux2}}=24C_{\text{lem:main\_aux1}}$.
--
--   See also `Auto.mainAuxTwo`,
--   `Auto.mainAuxOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3895-L3905
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L3895-L3905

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

theorem Auto.mainAuxTwo {n : ℕ} (hn : 2 ≤ n) (psi : SchwartzMap ℝ ℝ)
    (hpsi : aux_mainAuxiliaryTwoHypotheses psi)
    (f : ReductionNormalizedTuple n) :
    aux_variationBound (C_mainAuxTwo n) (fun x ↦ psi x) f.1 := by sorry
