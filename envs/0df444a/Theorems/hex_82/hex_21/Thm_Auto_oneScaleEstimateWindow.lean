-- Prove2me | Theorems.hex_82.hex_21.Thm_Auto_oneScaleEstimateWindow
-- name    : Auto.oneScaleEstimateWindow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:57:13.254124+00:00
-- url     : https://prove2.me/theorems/822188db-e1dd-4f55-9d38-03d545dd1098
-- title:
--   Auto: one Scale Estimate Window
-- statement:
--   **Proposition.**
--
--   Let $a\in A$. For $j\in \mathbb{Z}$, we set
--
--   $$
--   M_j=(\phi_{0,a(j-1)})^{\otimes 2} - (\phi_{0,a(j)})^{\otimes 2}
--   $$
--
--   and $\mathbf{M}=(M_j)_{j\in \mathbb{Z}}$. Then
--
--   $$
--   \|\mathbf{M}\|_{\rm M(1)} \leq C_{\text{P:one-scale-estimate-window}},
--   $$
--
--   where $C_{\text{P:one-scale-estimate-window}}=2^9C_{\text{Universal pair}}^2$.
--
--   See also `Auto.oneScaleEstimateWindow`,
--   `Auto.uniPair`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1914-L1946
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1914-L1946

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.oneScaleEstimateWindow {n : ℕ} (hn : 2 ≤ n) (a : ℤ → ℝ)
    (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_oneScaleWindowSequence phi0 a) ≤ ENNReal.ofReal C_oneScaleEstimateWindow := by sorry
