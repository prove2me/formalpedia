-- Prove2me | Theorems.hex_a1.hex_2d.Thm_LogLogJam_lemma_5_4
-- name    : LogLogJam.lemma_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-11-10T20:27:18.353249+00:00
-- url     : https://prove2.me/theorems/a12d3a5d-57b6-4e4f-a08c-b718ffbb586b
-- title:
--   Lemma 5.4 — $p_{\mathrm{succ}}\le\frac{2\varepsilon}{E}(1+\pi\sqrt{\bar J_T})$
-- statement:
--   Let $\lambda>1$ with energy $E>1$ and $\varepsilon\in(0,1/2)$. For every $T$-adaptive protocol with randomized Gaussian measurements, its success probability on Task 5.1 satisfies
--
--   $$
--   p_{\mathrm{succ}}\le\frac{2\varepsilon}{E}\Big(1+\pi\sqrt{\bar J_T}\Big),
--   $$
--
--   where $\bar J_T$ is the expected Fisher information of the protocol after its $T$ rounds. Success therefore requires $\bar J_T$ of order $E^2/\varepsilon^2$.
--
--   Differences from the source:
--
--   - reading: no hypotheses printed on $\varepsilon$ and $E$ → $\varepsilon\in(0,1/2)$, $E>1$; reason: the proof applies Lemma 5.3, whose hypotheses these are; the section's standing setting
--   - encoding: a Gaussian measurement with seed $W\in\mathrm{Cov}_k$ applied to the quantum state $\rho_\theta^{\otimes k}$ → its classical outcome law, the density $f^W_\theta(y)=\exp(-y^\top D^{-1}y)/(\pi^k\sqrt{\det D})$ with $D=V_\theta\otimes I_k+W$; reason: §4.2 (p.17) defines a Gaussian measurement by this outcome law on Gaussian states, and every measurement in the statement is applied to copies of $\rho_\theta$; same instances
--   - generalization: Definition 4.4: the measurement map gives, at each history, a randomized Gaussian measurement on a number $k$ of copies fixed by the history → a Markov kernel from histories to pairs $(k,W)$, so $k$ may also be random given the history; the drawn seed is recorded in the observation; reason: Definition 4.4's protocols are the kernels whose $k$-marginal is a Dirac mass; continuous ensembles are allowed by p.17
--   - encoding: the protocol's maps (no regularity stated) → the seed kernels and the output map are measurable, and seeds lie in $\mathrm{Cov}_k$ almost surely; reason: without measurability the success probability is undefined; this excludes only undefined cases
--   - encoding: $\theta\in\mathbb T=\mathbb R/\pi\mathbb Z$, uniform law and integrals on $\mathbb T$ → $\theta\in\mathbb R$ with $\pi$-periodic objects; uniform law and integrals over $[0,\pi)$; reason: $V_{\lambda,\theta}$ is $\pi$-periodic, so $[0,\pi)$ is one period; same instances
--   - encoding: the trace distance $D_{\mathrm{tr}}(\rho_{\theta'},\rho_\theta)$ of quantum states → $\sqrt{1-2/\sqrt{\det(V_{\lambda,\theta}+V_{\lambda,\theta'})}}$; reason: Lemma 4.1 (pp.15–16) for pure zero-mean single-mode Gaussian states; same values
--   - encoding: probabilities, expectations and Fisher informations as real numbers → values in $[0,\infty]$ (lower Lebesgue integrals of nonnegative functions); reason: every quantity is a nonnegative integral; the extended value avoids junk zeros for non-integrable integrands and agrees with the real value when finite
--   - encoding: energy $E>1/2$ and $\lambda>1$ the solution of $E=\tfrac14(\lambda+\lambda^{-1})$ → $\lambda>1$ as the parameter, $E=\mathrm{energy}\,\lambda=(\lambda+\lambda^{-1})/4$; reason: $\lambda\mapsto(\lambda+\lambda^{-1})/4$ is a bijection from $(1,\infty)$ onto $(1/2,\infty)$; same instances
-- source:
--   Chen, Gong, Ye, Zhang, The log log jam in Gaussian state tomography, arXiv:2607.12983 (version of November 3, 2026, sha256 97b751ca…), Lemma 5.4, p.24 (PDF p.27)

import Mathlib
import Definitions.hex_26.hex_54.Def_LogLogJam_GaussProtocol

open scoped ENNReal

namespace LogLogJam

/-- **Lemma 5.4** (arXiv:2607.12983, version of November 3, 2026, sha256 97b751ca…, Lemma 5.4, p.24): "The success probability of P in solving Task 5.1 is at
most p_succ ≤ (2ε/E)(1 + π √J̄_T)."

For every `T`-adaptive protocol with randomized Gaussian measurements, with `ε ∈ (0, 1/2)` and
`E > 1`, the hypotheses of Lemma 5.3 which the proof uses. -/
theorem lemma_5_4 {T : ℕ} (P : GaussProtocol T) (lam ε : ℝ) (hlam : 1 < lam)
    (hE : 1 < energy lam) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    succProb lam ε P ≤
      ENNReal.ofReal (2 * ε / energy lam) *
        (1 + ENNReal.ofReal Real.pi * (Jbar lam P T) ^ (1 / 2 : ℝ)) := by sorry

end LogLogJam
