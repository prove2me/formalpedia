-- Prove2me | Theorems.hex_a1.hex_1c.Thm_MonotoneMVJump_Compare_lemma_3_second
-- name    : MonotoneMVJump.Compare.lemma_3_second
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T02:54:03.59482+00:00
-- url     : https://prove2.me/theorems/a11c3476-762f-521c-9b62-5a026e05adf8
-- title:
--   Lemma 3 for $K^2$, pp. 24–26 — $f(z,t)=\mathbb E[f(Z_T,T)K_T^2]$
-- statement:
--   Let $Z=Z^{z,t}$ be the factor process (3) started at $Z_t=z$, $t<T$, in the jump-diffusion market of the paper under its standing assumptions and the Conditions of Proposition 1. Let $c,\sigma_0:\mathbb R\times[0,T]\to\mathbb R$ be measurable and bounded. Let $\gamma_0(z,s,p)$ be measurable with $\int_{\mathbb R}\gamma_0(z,s,p)^2\nu(dp)$ finite and bounded on $\mathbb R\times[0,T]$. Let $K$ solve the linear SDE
--   $$dK_s=K_s\,c(Z_s,s)\,ds+K_s\,\sigma_0(Z_s,s)\,dW^1_s+K_{s-}\int_{\mathbb R}\gamma_0(Z_s,s,p)\,\tilde N(ds,dp),\qquad K_t=1 .$$
--   Let $f$ be continuous on $\mathbb R\times[0,T]$, $C^1$ in time on $(0,T)$ and $C^2$ in space on $[0,T)$, with $f,f_t,f_z,f_{zz}$ continuous and bounded there (the class of the paper's solution $G$). If on $\mathbb R\times(0,T)$
--   $$f_t+\big(a(z)+2\rho_W b(z)\sigma_0(z,s)\big)f_z+\tfrac12 b(z)^2f_{zz}+\Big(2c(z,s)+\sigma_0(z,s)^2+\int_{\mathbb R}\gamma_0(z,s,p)^2\nu(dp)\Big)f=0,$$
--   then
--   $$f(z,t)=\mathbb E\big[f(Z_T,T)\,K_T^2\big].$$
--
--   This is Lemma 3 applied to $K^2$, as in the computation of $\mathbb E_{z,t}[R_T^2]$ on p. 26. By Itô's formula, $K^2$ solves the linear SDE with drift $2c+\sigma_0^2+\int\gamma_0^2d\nu$, Brownian coefficient $2\sigma_0$ and jump coefficient $2\gamma_0+\gamma_0^2$. With $f=H$, $c=\zeta(\mu-r)$, $\sigma_0=\zeta\sigma$ and $\gamma_0=\zeta\gamma$, equation (42) together with the identity $2\zeta(\mu-r)+\zeta^2\sigma^2+\zeta^2\int\gamma^2d\nu=\frac{\sigma^2b^2\rho_W^2}{\Sigma}\frac{H_z^2}{H^2}-\lambda$ is exactly the hypothesis, and the lemma gives $\mathbb E_{z,t}[R_T^2]=H(z,t)$.
--
--   **Formalization Note** As in the first-moment version, only $\int\gamma_0^2\,d\nu$ is assumed bounded. The SDE for $K$ is `Market.IsJumpIto`.
-- source:
--   B. Li, Z. Liang, L. Pang, Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model, arXiv:2211.14473v2, p. 24 Lemma 3 and its application in the proof of Theorem 8, p. 26 (equations (41), (42))

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare

/-- Lemma 3 (p. 24) applied to `K²`, as in the computation of `E[R_T²]` (p. 26): if `K` solves
`dK = K c ds + K σ₀ dW¹ + K₋ ∫ γ₀ dÑ`, `K_t = 1`, and `f` solves
`f_t + (a + 2ρ_W b σ₀) f_z + ½ b² f_zz + (2c + σ₀² + ∫ γ₀² dν) f = 0`, then
`f(z, t) = E[f(Z_T, T) K_T²]`. -/
theorem lemma_3_second {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing)
    (hP1 : PropOneConditions M) (t : ℝ≥0) (ht : t < M.T) (z : ℝ) (Z : ℝ≥0 → Ω → ℝ)
    (hZ : M.IsFactor t z Z) (f : ℝ → ℝ → ℝ)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ Set.Icc 0 (M.T : ℝ)))
    (hf_t : ∀ w, ∀ s ∈ Set.Ioo 0 (M.T : ℝ), DifferentiableAt ℝ (fun v => f w v) s)
    (hf_z : ∀ s ∈ Set.Ico 0 (M.T : ℝ), Differentiable ℝ (fun w => f w s))
    (hf_zz : ∀ s ∈ Set.Ico 0 (M.T : ℝ), Differentiable ℝ (fun w => dz f w s))
    (hf_ct : ContinuousOn (Function.uncurry (dt f)) (Set.univ ×ˢ Set.Ioo 0 (M.T : ℝ)))
    (hf_cz : ContinuousOn (Function.uncurry (dz f)) (Set.univ ×ˢ Set.Ico 0 (M.T : ℝ)))
    (hf_czz : ContinuousOn (Function.uncurry (dzz f)) (Set.univ ×ˢ Set.Ico 0 (M.T : ℝ)))
    (hf_bdd : ∃ C : ℝ, ∀ w, (∀ s ∈ Set.Icc 0 (M.T : ℝ), |f w s| ≤ C) ∧
      (∀ s ∈ Set.Ico 0 (M.T : ℝ), |dz f w s| ≤ C ∧ |dzz f w s| ≤ C) ∧
      ∀ s ∈ Set.Ioo 0 (M.T : ℝ), |dt f w s| ≤ C)
    (c σ₀ : ℝ → ℝ → ℝ) (γ₀ : ℝ → ℝ → ℝ → ℝ)
    (hc_meas : Measurable fun q : ℝ × Set.Icc (0 : ℝ) M.T => c q.1 q.2)
    (hσ₀_meas : Measurable fun q : ℝ × Set.Icc (0 : ℝ) M.T => σ₀ q.1 q.2)
    (hγ₀_meas : Measurable fun q : (ℝ × Set.Icc (0 : ℝ) M.T) × ℝ => γ₀ q.1.1 q.1.2 q.2)
    (hcoef : ∃ C : ℝ, ∀ w, ∀ s ∈ Set.Icc 0 (M.T : ℝ), |c w s| ≤ C ∧ |σ₀ w s| ≤ C ∧
      Integrable (fun p => γ₀ w s p ^ 2) M.ν ∧ ∫ p, γ₀ w s p ^ 2 ∂M.ν ≤ C)
    (hpde : ∀ w, ∀ s ∈ Set.Ioo 0 (M.T : ℝ),
      dt f w s + (M.a w + 2 * M.ρW * M.b w * σ₀ w s) * dz f w s
        + 1 / 2 * M.b w ^ 2 * dzz f w s
        + (2 * c w s + σ₀ w s ^ 2 + ∫ p, γ₀ w s p ^ 2 ∂M.ν) * f w s = 0)
    (K : ℝ≥0 → Ω → ℝ)
    (hK : M.IsJumpIto t 1 (fun u ω => K u ω * c (Z u ω) u) (fun u ω => K u ω * σ₀ (Z u ω) u)
      (fun _ _ => 0) (fun u ω p => Function.leftLim (fun v => K v ω) u * γ₀ (Z u ω) u p) K) :
    ∫ ω, f (Z M.T ω) M.T * K M.T ω ^ 2 ∂M.P = f z t := by sorry

end MonotoneMVJump.Compare
