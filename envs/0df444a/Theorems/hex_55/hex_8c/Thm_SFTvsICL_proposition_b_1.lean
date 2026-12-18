-- Prove2me | Theorems.hex_55.hex_8c.Thm_SFTvsICL_proposition_b_1
-- name    : SFTvsICL.proposition_b_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:42.183243+00:00
-- url     : https://prove2.me/theorems/558cd592-6035-5045-9040-cbc4e556d26f
-- title:
--   Proposition B.1 — Gaussian designs: unbiased Gram matrices, operator-norm concentration with universal constants, rank deficiency
-- statement:
--   Let $V\in\mathbb R^{d\times d}$ be orthogonal, $N,\tilde N\ge1$, $\pi_1\ge\dots\ge\pi_r>0$, $s_i\ge0$. Let $G_X=V\mathrm{diag}(\pi_1..\pi_r,0..0)V^\top$ and $G_{\tilde X}=V\mathrm{diag}(s)V^\top$. Let $X$ have i.i.d. rows $N(0,G_X/N)$, and let $\tilde X$ have i.i.d. rows $N(0,G_{\tilde X}/\tilde N)$, independent of $X$.
--   1. $\mathbb E[X^\top X]=G_X$ and $\mathbb E[\tilde X^\top\tilde X]=G_{\tilde X}$.
--   2. There are universal constants $c,C>0$ such that for every $t\ge0$
--   $$\mathbb P\Big(\|X^\top X-G_X\|_2\le C\|G_X\|_2\big(\sqrt{(d+t)/N}+(d+t)/N\big)\Big)\ge1-2e^{-ct},$$
--      and the same holds for $\tilde X$ with $\tilde N$.
--   3. For fixed $d$ and every $\delta\in(0,1)$ there is $K$ such that, with probability at least $1-\delta$, both $\|X^\top X-G_X\|_2\le K\|G_X\|_2\sqrt{d/N}$ and $\|\tilde X^\top\tilde X-G_{\tilde X}\|_2\le K\|G_{\tilde X}\|_2\sqrt{d/\tilde N}$.
--   4. If $r<d$, then $\Sigma_X=G_X/N$ has rank $r$, and almost surely every row of $X$ lies in the span of the first $r$ columns of $V$.
--
--   Differences from the source:
--   - encoding: universal constants c, C > 0 for every t ≥ 0 → ∃ c C > 0 quantified before d, N, Ñ, V, π, s, the probability space and the designs; reason: 'universal' means independent of all of them (Trap 8)
--   - reading: 'In particular, for fixed d and t = Θ(log(1/δ)), both deviations are O(‖G‖₂√(d/N)) with probability at least 1 − δ' → for every d and δ ∈ (0, 1) there is K (depending only on d, δ) such that, with probability at least 1 − δ, both ‖XᵀX − G_X‖₂ ≤ K‖G_X‖₂√(d/N) and ‖X̃ᵀX̃ − G_X̃‖₂ ≤ K‖G_X̃‖₂√(d/Ñ), for every N, Ñ ≥ 1; reason: the explicit content of the O-statement with fixed d; 'both' is read as the joint event
--   - encoding: rows i.i.d. N(0, Σ_X), X̃ independent of X; ‖·‖₂ operator norm → IsGaussianDesign (iIndepFun rows, HasLaw multivariateGaussian, IndepFun X X̃) on any probability space (Ω : Type u); opNorm2 = operator norm of toEuclideanCLM; reason: standard probabilistic encoding
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition B.1, pp. 36–37

import Mathlib
import Definitions.hex_da.hex_aa.Def_SFTvsICL_Stat

namespace SFTvsICL

open Matrix MeasureTheory ProbabilityTheory

universe u

/-- **Proposition B.1** (arXiv:2607.14371v1, pp. 36–37), Gaussian designs (`IsGaussianDesign`:
`V` orthogonal, `N, Ñ ≥ 1`, `π_1 ≥ ⋯ ≥ π_r > 0`, `s_i ≥ 0`, rows of `X` i.i.d. `N(0, G_X/N)`, rows
of `X̃` i.i.d. `N(0, G_X̃/Ñ)`, `X̃` independent of `X`).
1. (Unbiasedness) `E[XᵀX] = G_X` and `E[X̃ᵀX̃] = G_X̃`.
2. (Operator-norm control) There are universal constants `c, C > 0` such that for every `t ≥ 0`,
   `P(‖XᵀX − G_X‖₂ ≤ C‖G_X‖₂(√((d+t)/N) + (d+t)/N)) ≥ 1 − 2e^{−ct}`, and the same for `X̃` with `Ñ`.
3. (In particular) for fixed `d` and every `δ ∈ (0, 1)` there is `K` (depending only on `d` and
   `δ`) such that, with probability at least `1 − δ`, both `‖XᵀX − G_X‖₂ ≤ K‖G_X‖₂√(d/N)` and
   `‖X̃ᵀX̃ − G_X̃‖₂ ≤ K‖G_X̃‖₂√(d/Ñ)`.
4. (Rank-deficient target) If `r < d`, `Σ_X = G_X/N` has rank `r` and almost surely every row of
   `X` lies in `range(V_r)`, the span of the first `r` columns of `V`. -/
theorem proposition_b_1 :
    (∀ {N Nt d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) (pv s : Fin d → ℝ) {Ω : Type u}
        [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → Matrix (Fin N) (Fin d) ℝ) (Xt : Ω → Matrix (Fin Nt) (Fin d) ℝ),
        IsGaussianDesign P X Xt V r pv s →
          (∀ i j, ∫ ω, ((X ω)ᵀ * X ω) i j ∂P = gramX V r pv i j) ∧
          (∀ i j, ∫ ω, ((Xt ω)ᵀ * Xt ω) i j ∂P = gramXt V s i j)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {N Nt d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) (pv s : Fin d → ℝ) {Ω : Type u}
        [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → Matrix (Fin N) (Fin d) ℝ) (Xt : Ω → Matrix (Fin Nt) (Fin d) ℝ),
        IsGaussianDesign P X Xt V r pv s → ∀ t : ℝ, 0 ≤ t →
          1 - 2 * Real.exp (-c * t) ≤ P.real {ω | opNorm2 ((X ω)ᵀ * X ω - gramX V r pv) ≤
            C * opNorm2 (gramX V r pv) * (Real.sqrt ((d + t) / N) + (d + t) / N)} ∧
          1 - 2 * Real.exp (-c * t) ≤ P.real {ω | opNorm2 ((Xt ω)ᵀ * Xt ω - gramXt V s) ≤
            C * opNorm2 (gramXt V s) * (Real.sqrt ((d + t) / Nt) + (d + t) / Nt)}) ∧
    (∀ (d : ℕ) (δ : ℝ), 0 < δ → δ < 1 → ∃ K : ℝ,
      ∀ {N Nt : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) (pv s : Fin d → ℝ) {Ω : Type u}
        [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → Matrix (Fin N) (Fin d) ℝ) (Xt : Ω → Matrix (Fin Nt) (Fin d) ℝ),
        IsGaussianDesign P X Xt V r pv s →
          1 - δ ≤ P.real {ω | opNorm2 ((X ω)ᵀ * X ω - gramX V r pv) ≤
              K * opNorm2 (gramX V r pv) * Real.sqrt (d / N) ∧
            opNorm2 ((Xt ω)ᵀ * Xt ω - gramXt V s) ≤ K * opNorm2 (gramXt V s) * Real.sqrt (d / Nt)}) ∧
    (∀ {N Nt d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) (pv s : Fin d → ℝ) {Ω : Type u}
        [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → Matrix (Fin N) (Fin d) ℝ) (Xt : Ω → Matrix (Fin Nt) (Fin d) ℝ),
        IsGaussianDesign P X Xt V r pv s → r < d →
          ((1 / (N : ℝ)) • gramX V r pv).rank = r ∧
          ∀ᵐ ω ∂P, ∀ n, X ω n ∈ Submodule.span ℝ
            ((fun j : Fin d => fun i => V i j) '' {j | (j : ℕ) < r})) := by sorry

end SFTvsICL
