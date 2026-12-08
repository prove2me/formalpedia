-- Prove2me | Theorems.hex_9b.hex_08.Thm_SmoothEntropyHT_theorem_11
-- name    : SmoothEntropyHT.theorem_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:43.710263+00:00
-- url     : https://prove2.me/theorems/9b080abf-5eef-5034-bceb-a7dfc7c36baf
-- title:
--   Theorem 11 — $D^{g(\varepsilon)}_{\max}(\rho\|\sigma)\le-\log\beta_{1-\varepsilon}(\rho\|\sigma)\le D^{\varepsilon'}_{\max}(\rho\|\sigma)+\log\frac1{\varepsilon-\varepsilon'}$
-- statement:
--   Let $\rho,\sigma$ be states with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$. For every $0<\varepsilon'<\varepsilon<1$,
--   $$D^{g(\varepsilon)}_{\max}(\rho\|\sigma)\le-\log\beta_{1-\varepsilon}(\rho\|\sigma)\le D^{\varepsilon'}_{\max}(\rho\|\sigma)+\log\frac1{\varepsilon-\varepsilon'},\qquad g(\varepsilon)=\sqrt{\varepsilon(2-\varepsilon)},$$
--   where $\beta_{1-\varepsilon}(\rho\|\sigma)$ is the least type II error $\operatorname{Tr}\Pi\sigma$ over tests $0\le\Pi\le I$ with type I error $\operatorname{Tr}(I-\Pi)\rho\le1-\varepsilon$.
--
--   Differences from the source:
--   - encoding: min in the definition of beta_eps (p. 7) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: -log beta with log base 2 → -elog2 beta in EReal (-log 0 = +inf); reason: same values; beta > 0 here, so the +inf case does not occur
--   - encoding: supp rho subset of supp sigma → SuppLE rho sigma: ker sigma inside ker rho; reason: for positive semidefinite operators the two conditions are equivalent
--   - encoding: min in Definition 2 (D^eps_max) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: D^eps_max with values in [-inf, +inf] (log 0 = -inf, +inf off support) → D^eps_max valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
--   - encoding: finite-dimensional Hilbert spaces H (Sec. II standing assumption) → C^d for a finite type d; operators Matrix d d C; reason: every finite-dimensional Hilbert space is isometric to C^d; all quantities are basis independent
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Theorem 11, p. 7

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences
import Definitions.hex_ce.hex_39.Def_SmoothEntropyHT_HypothesisTesting

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Theorem 11, p. 7: for states `ρ, σ` with `supp ρ ⊆ supp σ` and every `0 < ε' < ε < 1`,
`D^{g(ε)}_max(ρ‖σ) ≤ −log β_{1−ε}(ρ‖σ) ≤ D^{ε'}_max(ρ‖σ) + log (1/(ε − ε'))`,
where `g(ε) = √(ε(2 − ε))` and `β_{1−ε}` is the optimal type II error over all tests with type I
error at most `1 − ε` (`−log 0 = +∞`). -/
theorem theorem_11 {d : Type} [Fintype d] [DecidableEq d]
    (ρ σ : Matrix d d ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) (hsupp : SuppLE ρ σ)
    (ε' ε : ℝ) (h0 : 0 < ε') (h1 : ε' < ε) (h2 : ε < 1) :
    Dsmooth (Real.sqrt (ε * (2 - ε))) ρ σ ≤ -elog2 (betaOpt (1 - ε) ρ σ) ∧
      -elog2 (betaOpt (1 - ε) ρ σ) ≤
        Dsmooth ε' ρ σ + ((Real.logb 2 (1 / (ε - ε')) : ℝ) : EReal) := by sorry

end SmoothEntropyHT
