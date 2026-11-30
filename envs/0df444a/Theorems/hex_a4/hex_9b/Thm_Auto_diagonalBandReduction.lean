-- Prove2me | Theorems.hex_a4.hex_9b.Thm_Auto_diagonalBandReduction
-- name    : Auto.diagonalBandReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:52.25998+00:00
-- url     : https://prove2.me/theorems/a49b92fa-2c20-5998-a5ab-bfd59632f2c8
-- title:
--   Auto: diagonal Band Reduction
-- statement:
--   **Proposition (diagonal band - reduction variant).**
--
--   Let $a\in A$ and let $\mathcal P$, $(M_j)_{j\in \mathbb{Z}}$ be as in Proposition
--   `Auto.increaseDataReduction`. For $h\in\mathbb{N}$ with $h\ge1$ and $j\in\mathbb{Z}$, define
--
--   $$
--   L_{h,j}= M_j \ast_{(1,1)} (\Phi_{(2^{h-1}a(j))}-\Phi_{(2^{h}a(j))}),
--   $$
--
--   and for $j\in \mathbb{Z}$,
--
--   $$
--   L_{0,j}=M_j \ast_{(1,1)} (\Phi_{(a(j-1))}-\Phi_{(a(j))}).
--   $$
--
--   Let $\mathbf{L}_h=(L_{h,j})_{j\in \mathbb{Z}}$. Then
--
--   $$
--   \sum_{h\in \mathbb{N}} \|\mathbf{L}_h\|_{\rm M(1)} \leq C_{\text{diagonal band - reduction variant}}
--   $$
--
--   with  $C_{\text{diagonal band - reduction variant}} = 2^4(
--   C_{\text{lem:N-reduction}}
--   C_{\text{increase data - reduction variant}}
--     )^{1/2} + 2^3 C_{\text{increase data - reduction variant}}$.
--
--   See also `Auto.diagonalBandReduction`,
--   `Auto.nReduction`,
--   `Auto.increaseDataReduction`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L963-L1001
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L963-L1001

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

theorem Auto.diagonalBandReduction {n : ℕ} (hn : 2 ≤ n) (D : ReductionData) :
    ∑' h : ℕ,
      kernelSequenceSeminorm n 1 (by omega) (by omega)
        (aux_diagonalBandSequence D h) ≤ ENNReal.ofReal C_diagonalBandReduction := by sorry
