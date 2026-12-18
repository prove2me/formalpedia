-- Prove2me | Theorems.hex_98.hex_3a.Thm_RobustTrust_mva_attains_every_value
-- name    : RobustTrust.mva_attains_every_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:16:27.776206+00:00
-- url     : https://prove2.me/theorems/983ac249-1127-549b-a0de-e925818cd1a0
-- title:
--   Every value in $[1/N,1/2]$ is the MVA of some adviser
-- statement:
--   Let $\mu_0$ be a full-support prior on a finite state space $\Omega$ with $N=|\Omega|$ states. For every
--   $$\alpha'\in\left[\tfrac1N,\tfrac12\right]$$
--   there is a Bayes-plausible distribution of posteriors $\tau'$ with barycenter $\mu_0$, of rank $R(\tau')\ge2$, whose minimal viable alignment is exactly $\alpha'$:
--   $$\mathrm{MVA}(\tau')=\alpha'.$$
--
--   So the bounds $1/N\le \mathrm{MVA}\le 1/2$ of Theorem 3 (3) are the only restrictions on the minimal viable alignment.
-- source:
--   Dworczak & Smolin, Robust Trust, arXiv:2602.09490v3, Theorem 3 (5), p. 23 (PDF 24); Lemma 7, p. 57-58 (PDF 58-59)

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem mva_attains_every_value {Ω : Type} [Fintype Ω] (μ₀ : Belief Ω)
    (hμ₀ : ∀ ω, 0 < μ₀.1 ω) :
    ∀ α' ∈ Icc (1 / (Fintype.card Ω : ℝ)) (1 / 2),
      ∃ τ' : Measure (Belief Ω),
        IsAdviserInfo μ₀ τ' ∧ 2 ≤ adviceRank τ' ∧ mva τ' μ₀ = α' := by sorry

end RobustTrust
