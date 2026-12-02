-- Prove2me | Theorems.hex_c5.hex_b4.Thm_SmoothAmbEq_Gaussian_betaZ_flow
-- name    : SmoothAmbEq.Gaussian.betaZ_flow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:18:51.673791+00:00
-- url     : https://prove2.me/theorems/c5b42e6e-d04d-5cc3-bca5-cb817a6ded1a
-- title:
--   Flow property of the posterior-mean process β^z
-- statement:
--   For $t_0\le t$ write $\beta^{z;t_0,\beta}$ for the posterior-mean process started at $\beta^z_{t_0}=\beta$, given by (C.1):
--   $$\beta^{z;t_0,\beta}_s=\zeta(s)\Big[\zeta(t_0)^{-1}\beta+z\sigma^{-2}(s-t_0)+\sigma^{-1}(W_s-W_{t_0})\Big],\qquad \zeta(s)=\frac{\sigma^2\sigma_0^2}{\sigma^2+s\sigma_0^2}.$$
--
--   **Claim.** For every $t\ge0$, every $s$ and every path,
--   $$\beta^{z;\,t,\ \beta^{z;t_0,\beta}_t}_s=\beta^{z;t_0,\beta}_s .$$
--   Restarting the process at time $t$ from its current value $\beta^{z;t_0,\beta}_t$ reproduces the original path.
--
--   This flow identity underlies the Markov property of $\beta^z$, which the paper uses whenever it conditions on $\beta^z_t=\beta$, for instance in Lemmas C.1 and C.3 and in Steps 2–6 of Appendix G. It reduces statements about $\beta^z$ started at time $0$ to statements about $\beta^z$ started at an intermediate time $t$ from a random initial value.
--
--   **Formalization Note** The identity is purely algebraic and holds for every path. It only needs $\zeta(t)\neq0$, which holds for $t\ge0$.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix C (Some Results on β^z), closed form (C.1); the Markov property of β^z used when conditioning on β^z_t = β in Lemma C.1, Lemma C.3 and Appendix G

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Flow (Markov) property of the closed form (C.1) (Appendix C): restarting `β^z` at time
`t ≥ 0` from its current value reproduces the same path,
`β^{z; t, β^{z;t₀,β}_t}_s = β^{z; t₀, β}_s` for every `s` and every path. -/
theorem betaZ_flow (M : Model) {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (z β : ℝ) {t₀ t : ℝ}
    (ht : 0 ≤ t) (s : ℝ) (ω : Ω) :
    betaZ M W z t (betaZ M W z t₀ β t ω) s ω = betaZ M W z t₀ β s ω := by
  sorry

end SmoothAmbEq.Gaussian
