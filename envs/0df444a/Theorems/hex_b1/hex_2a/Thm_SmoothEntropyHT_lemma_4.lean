-- Prove2me | Theorems.hex_b1.hex_2a.Thm_SmoothEntropyHT_lemma_4
-- name    : SmoothEntropyHT.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:56.987501+00:00
-- url     : https://prove2.me/theorems/b12a0613-03e3-5e95-8969-1cd608b1cec0
-- title:
--   Lemma 4 — the smoothing bound (6) and monotonicity of $\operatorname{Tr}\Delta_+(\lambda)$ and $\varepsilon(\lambda)$
-- statement:
--   Let $\rho$ be a state and $\sigma\ge0$ with $\rho\sigma\ne0$; put $\Delta_+(\lambda)=(\rho-\lambda\sigma)_+$ and $\varepsilon(\lambda)=\sqrt{\operatorname{Tr}\Delta_+(\lambda)(2-\operatorname{Tr}\Delta_+(\lambda))}$. Then for every $\lambda>0$
--   $$D^{\varepsilon(\lambda)}_{\max}(\rho\|\sigma)\le\log\frac{\lambda}{\sqrt{1-\varepsilon(\lambda)^2}}\qquad(6)$$
--   (the right side is $+\infty$ when $\varepsilon(\lambda)=1$). The function $\lambda\mapsto\operatorname{Tr}\Delta_+(\lambda)$ is convex on $\mathbb R$. If moreover $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, then $D_{\max}(\rho\|\sigma)$ is a real number $D$, and both $\lambda\mapsto\operatorname{Tr}\Delta_+(\lambda)$ and $\lambda\mapsto\varepsilon(\lambda)$ are strictly decreasing and continuous on $[0,2^{D}]$ with range $[0,1]$.
--
--   Differences from the source:
--   - encoding: log(lambda / sqrt(1 - eps(lambda)^2)), +inf when eps(lambda) = 1 → elog2 lambda - elog2 (sqrt(1 - eps(lambda)^2)) in EReal; reason: for lambda > 0 the first term is finite and the second is -inf exactly when eps(lambda) = 1, so the difference is the printed value, +inf in that case
--   - encoding: the interval [0, 2^{D_max(rho||sigma)}] with D_max(rho||sigma) < +inf (proof, p. 5) → ∃ D : ℝ, Dmax ρ σ = D, and the interval Icc 0 (2^D); reason: names the real endpoint; under supp rho ⊆ supp sigma D_max is finite, as the proof states, so the clause adds no condition
--   - reading: the interval printed with brackets in the text layer → the closed interval [0, 2^D]; reason: the page image (PDF p. 5) shows closed brackets; Tr Delta_+(0) = 1 and Tr Delta_+(2^D) = 0 give the printed range [0, 1]
--   - encoding: supp rho subset of supp sigma → SuppLE rho sigma: ker sigma inside ker rho; reason: for positive semidefinite operators the two conditions are equivalent
--   - encoding: D^eps_max with values in [-inf, +inf] (log 0 = -inf, +inf off support) → D^eps_max valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
--   - encoding: finite-dimensional Hilbert spaces H (Sec. II standing assumption) → C^d for a finite type d; operators Matrix d d C; reason: every finite-dimensional Hilbert space is isometric to C^d; all quantities are basis independent
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Lemma 4, p. 4

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Lemma 4, pp. 4–5: let `ρ` be a state and `σ ≥ 0` with `ρσ ≠ 0`, `Δ₊(λ) = (ρ − λσ)₊` and
`ε(λ) = √(Tr Δ₊(λ) (2 − Tr Δ₊(λ)))`. Then
(6) `D^{ε(λ)}_max(ρ‖σ) ≤ log (λ / √(1 − ε(λ)²))` for every `λ > 0` (`= +∞` when `ε(λ) = 1`);
`λ ↦ Tr Δ₊(λ)` is convex on the whole real line; and if moreover `supp ρ ⊆ supp σ`, then
`D_max(ρ‖σ)` is a real number `D` and both `λ ↦ Tr Δ₊(λ)` and `λ ↦ ε(λ)` are strictly decreasing
and continuous on `[0, 2^D]` with range `[0, 1]`. -/
theorem lemma_4 {d : Type} [Fintype d] [DecidableEq d]
    (ρ σ : Matrix d d ℂ) (hρ : IsDensity ρ) (hσ : σ.PosSemidef) (hρσ : ρ * σ ≠ 0) :
    let tΔ : ℝ → ℝ := fun l => rtr (posPart (ρ - l • σ))
    let eps : ℝ → ℝ := fun l => Real.sqrt (tΔ l * (2 - tΔ l))
    (∀ l : ℝ, 0 < l → Dsmooth (eps l) ρ σ ≤ elog2 l - elog2 (Real.sqrt (1 - eps l ^ 2))) ∧
    ConvexOn ℝ Set.univ tΔ ∧
    (SuppLE ρ σ → ∃ D : ℝ, Dmax ρ σ = (D : EReal) ∧
      StrictAntiOn tΔ (Set.Icc 0 ((2 : ℝ) ^ D)) ∧ ContinuousOn tΔ (Set.Icc 0 ((2 : ℝ) ^ D)) ∧
      tΔ '' Set.Icc 0 ((2 : ℝ) ^ D) = Set.Icc 0 1 ∧
      StrictAntiOn eps (Set.Icc 0 ((2 : ℝ) ^ D)) ∧ ContinuousOn eps (Set.Icc 0 ((2 : ℝ) ^ D)) ∧
      eps '' Set.Icc 0 ((2 : ℝ) ^ D) = Set.Icc 0 1) := by sorry

end SmoothEntropyHT
