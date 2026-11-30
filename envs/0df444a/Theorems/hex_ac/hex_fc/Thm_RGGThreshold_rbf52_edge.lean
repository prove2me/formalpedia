-- Prove2me | Theorems.hex_ac.hex_fc.Thm_RGGThreshold_rbf52_edge
-- name    : RGGThreshold.rbf52_edge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:09.890612+00:00
-- url     : https://prove2.me/theorems/acfc3638-f30e-5d43-a0ac-a2b379d2e6c8
-- title:
--   One-edge comparison of the sphere law with a Gaussian factor
-- statement:
--   Let $S_k$ be the law of the first coordinate $y(1)$ of a uniform point $y$ of $S^{k-1}\subset\mathbb R^k$ (unscaled), and let $\Phi$, $\lambda=\phi/\Phi$ be as usual. There is an absolute constant $C_4\ge0$ such that for every integer $k\ge3$ and all real $\theta,\tilde t$, writing $c=\sqrt k\,\theta$,
--
--   $$\Pr_{x\sim S_k}[x\ge\theta]\le\Phi(-\tilde t)\exp\!\Big(C_4\frac{1+c^4}{k}+\lambda(-\tilde t)(\tilde t-c)\Big),$$
--
--   and, if moreover $\theta\ge0$,
--
--   $$\Pr_{x\sim S_k}[x<\theta]\le\Phi(\tilde t)\exp\!\Big(C_4\frac{1+c^4}{k}-\lambda(\tilde t)(\tilde t-c)\Big).$$
--
--   This is the per-edge estimate in the proof of Lemma 5.2(a): the probability that a revealed coordinate agrees with the graph $H$ on the edge $\{v,i\}$ is compared with the Gaussian factor $\Phi_{v,vi}$, with a first-order correction from Lemma 4.1 and a $(1+c^4)/k$ correction from Lemma 4.4.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §5, proof of Lemma 5.2(a), p.16 (comparison of $\Pr_{S_k}$ with $\Phi_{v,vi}$ via Lemmas 4.1 and 4.4)

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn

namespace RGGThreshold

theorem rbf52_edge : ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ k : ℕ, 3 ≤ k → ∀ θ tt : ℝ,
    (sphMarg k).real (Set.Ici θ) ≤ gaussCDF (-tt) *
        Real.exp (C₄ * ((1 + (Real.sqrt k * θ) ^ 4) / k) +
          millsLam (-tt) * (tt - Real.sqrt k * θ)) ∧
    (0 ≤ θ → (sphMarg k).real (Set.Iio θ) ≤ gaussCDF tt *
        Real.exp (C₄ * ((1 + (Real.sqrt k * θ) ^ 4) / k) +
          -millsLam tt * (tt - Real.sqrt k * θ))) := by sorry

end RGGThreshold
