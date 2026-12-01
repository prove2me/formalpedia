-- Prove2me | Theorems.hex_7d.hex_2a.Thm_MonotoneMVJump_Compare_mvU_le_mmvQ0
-- name    : MonotoneMVJump.Compare.mvU_le_mmvQ0
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:56:26.799161+00:00
-- url     : https://prove2.me/theorems/7d2ad934-54de-52c7-83b6-4e8d8de85355
-- title:
--   $U_\theta(X)\le V^0_\theta(X)$: MV utility is below MMV utility over $\mathcal Q_0$
-- statement:
--   Let $\mathbb P$ be a probability measure, $\theta>0$, and $X\in L^2(\mathbb P)$. Write
--   $$U_\theta(X)=E^{\mathbb P}[X]-\frac\theta2\operatorname{Var}^{\mathbb P}(X)$$
--   for the mean-variance utility and
--   $$V^0_\theta(X)=\inf_{\mathbb Q\in\mathcal Q_0}\Big\{E^{\mathbb Q}[X]+\frac1{2\theta}\Big(E^{\mathbb P}\Big[\Big(\frac{d\mathbb Q}{d\mathbb P}\Big)^2\Big]-1\Big)\Big\}$$
--   for the monotone mean-variance utility over $\mathcal Q_0=\{\mathbb Q\ll\mathbb P \text{ probability}: E^{\mathbb P}[(d\mathbb Q/d\mathbb P)^2]<\infty\}$. Then
--   $$U_\theta(X)\le V^0_\theta(X).$$
--
--   This is the first inequality $V_{MV}(X^\pi_T)\le V^0_{MMV}(X^\pi_T)$ in the proof of Theorem 9, quoted there from the properties of MMV preferences in Maccheroni et al. (2009).
--
--   **Formalization Note** Both utilities are compared in `EReal`; only the probability measure `M.P` of the market is used.
-- source:
--   Li, Liang, Pang, Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model, https://arxiv.org/abs/2211.14473v2, p. 28, proof of Theorem 9 (inequality V_MV ≤ V^0_MMV, citing Maccheroni et al. 2009)

import Mathlib
import Definitions.hex_1c.hex_31.Def_MonotoneMVJump_Compare_Problems

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare

/-- Proof of Theorem 9 (p. 28), first inequality: for `X ∈ L²(ℙ)` the MV utility is at most the
MMV utility over `𝒬₀`: `U_θ(X) ≤ V⁰_θ(X)`. -/
theorem mvU_le_mmvQ0 {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) [IsProbabilityMeasure M.P]
    (θ : ℝ) (hθ : 0 < θ) (X : Ω → ℝ) (hX : MemLp X 2 M.P) :
    ((M.mvU θ X : ℝ) : EReal) ≤ M.mmvQ0 θ X := by sorry

end MonotoneMVJump.Compare
