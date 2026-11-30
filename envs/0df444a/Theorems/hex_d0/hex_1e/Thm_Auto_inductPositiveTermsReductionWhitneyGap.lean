-- Prove2me | Theorems.hex_d0.hex_1e.Thm_Auto_inductPositiveTermsReductionWhitneyGap
-- name    : Auto.inductPositiveTermsReductionWhitneyGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:57.570011+00:00
-- url     : https://prove2.me/theorems/d01eed97-b26f-500a-8fd2-d6c1835e1e7d
-- title:
--   Auto: induct Positive Terms Reduction Whitney Gap
-- statement:
--   **Proposition (induct positive terms - reduction variant, Whitney, with gap).**
--
--   Let $a\in {\rm A}$ satisfy $a(j)\geq 2^{11}a(j-1)$ for every $j\in\mathbb Z$. Let
--   $M_j:\mathbb{R}^2\to \mathbb{R}$ be of the form
--
--   $$
--   M_j=\Psi_{(a(j))}
--   $$
--
--   for every $j\in\mathbb{Z}$, where $\Psi:\mathbb{R}^2\to \mathbb{R}$ is a Schwartz function
--   satisfying $\Psi(v_0,v_1)=\Psi(v_1,v_0)$ for all $v=(v_0,v_1)\in\mathbb{R}^2$,
--
--   $$
--   \int_{\mathbb{R}^2} g(v_0){g(v_1)}\Psi(v)\,dv\ge 0
--   $$
--
--   for all bounded measurable $g:\mathbb{R}\to\mathbb{R}$,
--
--   $$
--   \mathrm{supp}(\widehat{\Psi}) \subset \mathrm{Ann}_1(1, 2^3)^2,
--   $$
--
--   for $m\in [3)$ and $\xi \in \mathbb{R}$,
--
--   $$
--   \Big|\tfrac{d^m}{d\xi^{m}} \widehat{\Psi}(\xi,-\xi)\Big| \leq 1,
--   $$
--
--   and for all $v\in\mathbb{R}^2$,
--
--   $$
--   |\Psi(v)| \le \sum_{u=0}^1 \langle(W_u v)_0\rangle^{3/2} \langle (W_u v)_1\rangle^{3/2}.
--   $$
--
--   Then with $\mathbf{M}=(M_j)_{j\in\mathbb{Z}}$,
--
--   $$
--   \|\mathbf{M}\|_{\rm M(1)} \le C_{\text{induct positive terms - reduction variant, Whitney, with
--   gap}}.
--   $$
--
--   where
--
--   $$
--   C_{\text{induct positive terms - reduction variant, Whitney, with gap}}
--   =2C_{\text{induct positive terms - reduction variant, non-Whitney, skip terms}}
--   +2^{19}(C_{\text{Universal pair}}^2+C_{\text{lem:Phij\_prop}}^2)C_{\text{diagonal band - reduction
--   variant}}.
--   $$
--
--   See also `Auto.inductPositiveTermsReductionWhitneyGap`,
--   `Auto.inductPositiveTermsReductionNonWhitneySkip`,
--   `Auto.uniPair`,
--   `Auto.phiJProperties`,
--   `Auto.diagonalBandReduction`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5245-L5460
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5245-L5460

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

theorem Auto.inductPositiveTermsReductionWhitneyGap {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a)
    (hgap : ∀ j : ℤ, (2 : ℝ) ^ 11 * a (j - 1) ≤ a j)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : WhitneyKernelData) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_whitneySequence Psi.kernel a) ≤
        ENNReal.ofReal (C_inductPositiveTermsReductionWhitneyGap n) := by sorry
