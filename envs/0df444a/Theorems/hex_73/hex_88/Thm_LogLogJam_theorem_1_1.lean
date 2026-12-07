-- Prove2me | Theorems.hex_73.hex_88.Thm_LogLogJam_theorem_1_1
-- name    : LogLogJam.theorem_1_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-11-10T20:27:24.653017+00:00
-- url     : https://prove2.me/theorems/73884f7a-8e81-4b3e-a3f6-e4783bab98b4
-- title:
--   Theorem 1.1 — learning pure Gaussian states with Gaussian measurements requires $\Omega(\log\log E+1/\varepsilon^2)$ copies
-- statement:
--   There are constants $c>0$, $E_0>1$ and $\varepsilon_0\in(0,1/2]$ such that the following holds. Let $\lambda>1$ with energy $E=\tfrac14(\lambda+\lambda^{-1})\ge E_0$, and let $\varepsilon\in(0,\varepsilon_0)$. Every protocol that learns the squeezed vacuum $\rho_{\lambda,\theta}$, $\theta$ uniform on $\mathbb T$, to trace distance $\varepsilon$ with probability at least $2/3$ using (possibly adaptive, possibly entangled, possibly randomized) Gaussian measurements, with any number $T$ of rounds and at most $S$ copies in total, satisfies
--
--   $$
--   S\ge c\Big(\log\log E+\frac1{\varepsilon^2}\Big).
--   $$
--
--   So the $\log\log E$ energy dependence of the best known adaptive protocol [BMEM25] is unavoidable for Gaussian measurements, even entangled ones, and the $1/\varepsilon^2$ term cannot be beaten either. The hard instances are single-mode squeezed vacua with zero displacement.
--
--   **Formalization Note** The paper's proofs (Theorem 6.5) give the $\log\log E$ summand; the $1/\varepsilon^2$ summand is not proved in the paper.
--
--   Differences from the source:
--
--   - generalization: Task 4.2: output a description of any state, succeed with probability $\ge 2/3$ on every state of energy at most $E$ → Task 5.1: $\theta$ uniform on $\mathbb T$, output $\hat\theta$, succeed when $D_{\mathrm{tr}}(\rho_{\hat\theta},\rho_\theta)\le\varepsilon$ with probability $\ge2/3$; reason: Lemma 5.2 (p.22) turns a Task 4.2 protocol at accuracy $\varepsilon$ into a Task 5.1 protocol at $2\varepsilon$ with the same copies; the factor 2 is absorbed by $\Omega$, so the Lean bound implies the source's (the paper proves Theorems 6.2 and 6.5 this way)
--   - reading: $\Omega(\cdot)$ → constants $c>0$, $E_0>1$ (and $\varepsilon_0$) chosen before $\lambda,\varepsilon,T$, the protocol and $S$, with the bound for all $E\ge E_0$; reason: the standard two-parameter meaning of $\Omega$; $\log\log E$ is negative for $E<e$ and Theorem 6.5 assumes $E>1$
--   - generalization: Definition 4.4: the measurement map gives, at each history, a randomized Gaussian measurement on a number $k$ of copies fixed by the history → a Markov kernel from histories to pairs $(k,W)$, so $k$ may also be random given the history; the drawn seed is recorded in the observation; reason: Definition 4.4's protocols are the kernels whose $k$-marginal is a Dirac mass; continuous ensembles are allowed by p.17
--   - generalization: sample complexity: the maximum number of copies over consistent length-$T$ histories → `CopiesLe`: for every $\theta$, almost every length-$T$ history uses at most $S$ copies; reason: a weaker hypothesis: a bound on every consistent history implies the almost-sure bound
--   - encoding: the protocol's maps (no regularity stated) → the seed kernels and the output map are measurable, and seeds lie in $\mathrm{Cov}_k$ almost surely; reason: without measurability the success probability is undefined; this excludes only undefined cases
--   - encoding: a Gaussian measurement with seed $W\in\mathrm{Cov}_k$ applied to the quantum state $\rho_\theta^{\otimes k}$ → its classical outcome law, the density $f^W_\theta(y)=\exp(-y^\top D^{-1}y)/(\pi^k\sqrt{\det D})$ with $D=V_\theta\otimes I_k+W$; reason: §4.2 (p.17) defines a Gaussian measurement by this outcome law on Gaussian states, and every measurement in the statement is applied to copies of $\rho_\theta$; same instances
--   - encoding: $\theta\in\mathbb T=\mathbb R/\pi\mathbb Z$, uniform law and integrals on $\mathbb T$ → $\theta\in\mathbb R$ with $\pi$-periodic objects; uniform law and integrals over $[0,\pi)$; reason: $V_{\lambda,\theta}$ is $\pi$-periodic, so $[0,\pi)$ is one period; same instances
--   - encoding: the trace distance $D_{\mathrm{tr}}(\rho_{\theta'},\rho_\theta)$ of quantum states → $\sqrt{1-2/\sqrt{\det(V_{\lambda,\theta}+V_{\lambda,\theta'})}}$; reason: Lemma 4.1 (pp.15–16) for pure zero-mean single-mode Gaussian states; same values
--   - encoding: energy $E>1/2$ and $\lambda>1$ the solution of $E=\tfrac14(\lambda+\lambda^{-1})$ → $\lambda>1$ as the parameter, $E=\mathrm{energy}\,\lambda=(\lambda+\lambda^{-1})/4$; reason: $\lambda\mapsto(\lambda+\lambda^{-1})/4$ is a bijection from $(1,\infty)$ onto $(1/2,\infty)$; same instances
--   - encoding: probabilities, expectations and Fisher informations as real numbers → values in $[0,\infty]$ (lower Lebesgue integrals of nonnegative functions); reason: every quantity is a nonnegative integral; the extended value avoids junk zeros for non-integrable integrands and agrees with the real value when finite
--   - reading: accuracy $\varepsilon$ (no sign stated) → $0<\varepsilon<\varepsilon_0$; reason: $\varepsilon$ is a trace-distance accuracy, positive in Task 4.2 and Task 5.1; for $\varepsilon\le0$ the success set is $\theta$-null, so no protocol succeeds with probability $2/3$
-- source:
--   Chen, Gong, Ye, Zhang, The log log jam in Gaussian state tomography, arXiv:2607.12983 (version of November 3, 2026, sha256 97b751ca…), Theorem 1.1, p.1 (PDF p.4)

import Mathlib
import Definitions.hex_26.hex_54.Def_LogLogJam_GaussProtocol

open scoped ENNReal

namespace LogLogJam

/-- **Theorem 1.1** (Chen, Gong, Ye, Zhang, *The log log jam in Gaussian state tomography*,
arXiv:2607.12983, version of November 3, 2026, sha256 97b751ca…, Theorem 1.1, p.1): "Any protocol for learning pure Gaussian states to trace distance ε
using (possibly adaptive, possibly entangled) Gaussian measurements requires Ω(log log E + 1/ε²)
copies."

Stated for Task 5.1 (p.22): there are constants `c > 0`, `E₀ > 1`, `ε₀ ∈ (0, 1/2]`, fixed first,
such that for every squeezing `λ > 1` with energy `E = ¼(λ + λ⁻¹) ≥ E₀`, every accuracy
`ε ∈ (0, ε₀)`, every number of rounds `T` and every `T`-adaptive protocol with randomized,
possibly entangled Gaussian measurements that uses at most `S` copies and succeeds with
probability at least `2/3`, `c (log log E + 1/ε²) ≤ S`.

**Formalization Note**
1. Classical outcome model: a Gaussian measurement with seed `W ∈ Cov_k` on `ρ_θ^{⊗k}` is its outcome
   law `N(0, (V_θ^{⊕k} + W)/2)` (§4.2, §6).
2. Task 5.1 (uniform `θ`, output `θ̂`) in place of Task 4.2; Lemma 5.2 transfers the bound to Task 4.2
   with `ε ↦ 2ε`, absorbed by `Ω`.
3. `Ω` is read as: `c, E₀, ε₀` before `λ, ε, T`, the protocol and `S`.
4. The copy bound holds almost surely for every `θ`; seeds are randomized (kernels), `k` may be
   random, and the protocol's maps are measurable. -/
theorem theorem_1_1 :
    ∃ c E₀ ε₀ : ℝ, 0 < c ∧ 1 < E₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ lam : ℝ, 1 < lam → E₀ ≤ energy lam →
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (T : ℕ) (P : GaussProtocol T) (S : ℕ),
        CopiesLe lam P S → (2 / 3 : ℝ≥0∞) ≤ succProb lam ε P →
        c * (Real.log (Real.log (energy lam)) + 1 / ε ^ 2) ≤ S := by sorry

end LogLogJam
