-- Prove2me | Theorems.hex_c2.hex_87.Thm_Auto_lOneReduction
-- name    : Auto.lOneReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:57.115275+00:00
-- url     : https://prove2.me/theorems/c287295a-e02f-5006-b7bb-aedf8a8f4178
-- title:
--   Auto: l One Reduction
-- statement:
--   **Lemma.**
--
--   Let $a\in A$ and suppose that $(M_j)_{j\in\mathbb{Z}}\subset W_0(\mathbb{R}^2)$ satisfies for all
--   $\xi \in \mathbb{R}$ and $j\in \mathbb{Z}$
--
--   $$
--   \widehat{M_j}(\xi,-\xi)=0.
--   $$
--
--   Then
--
--   $$
--   \lim_{t\to\infty}
--       \| M_j\ast_{(1,1)}\Phi_{(t)} \|_1
--       =0
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1192-L1196
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1192-L1196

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

theorem Auto.lOneReduction (M : RealPlane → ℝ) (hM : MemW0 M)
    (hcancel : ∀ ξ : ℝ, aux_fourierPlane M (ξ, -ξ) = 0) :
    Tendsto (fun t : ℝ => eLpNorm (aux_largeScaleSmoothing M t) 1 volume)
      atTop (nhds 0) := by sorry
