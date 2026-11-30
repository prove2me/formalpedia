-- Prove2me | Theorems.hex_5f.hex_71.Thm_Auto_vanishingDiagonalReduction
-- name    : Auto.vanishingDiagonalReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:37.189388+00:00
-- url     : https://prove2.me/theorems/5f717192-de6f-5a37-bdc5-8763795302d8
-- title:
--   Auto: vanishing Diagonal Reduction
-- statement:
--   **Proposition (vanishing diagonal - reduction variant).**
--
--   Let $a\in A$ and let $\mathcal P$, $(M_j)_{j\in \mathbb{Z}}$ be as in Proposition
--   `Auto.increaseDataReduction`. In addition, assume that $\widehat{M_j}(\xi,\eta)$ is supported in
--   the set where $|\xi+\eta| \leq 2^{-1} (a(j-1))^{-1}$.
--   Let $\mathbf{M}=(M_j)_{j\in \mathbb{Z}}$. Then
--
--   $$
--   \|\mathbf{M}\|_{\rm M(1)} \leq C_{\text{diagonal band - reduction variant}}
--   $$
--
--   See also `Auto.diagonalBandReduction`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1642-L1659
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1642-L1659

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

theorem Auto.vanishingDiagonalReduction {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (hsupport : aux_frequencyDiagonalBound D) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j => aux_liftPlaneKernel (D.kernel j)) ≤
        ENNReal.ofReal C_diagonalBandReduction := by sorry
