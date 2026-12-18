-- Prove2me | Theorems.hex_84.hex_11.Thm_RobustTrust_mva_ge_inv_rank
-- name    : RobustTrust.mva_ge_inv_rank
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:16:35.516348+00:00
-- url     : https://prove2.me/theorems/841117f2-eb59-5c1c-ab00-f478b66088be
-- title:
--   $\mathrm{MVA}(\tau)\ge 1/R(\tau)$
-- statement:
--   Let $\mu_0$ be a full-support prior on the finite state space $\Omega$, and let $\tau$ be a Bayes-plausible distribution of posteriors with barycenter $\mu_0$. Let $R(\tau)=\dim\operatorname{span}(\operatorname{supp}\tau)\ge 2$ be the rank of the adviser's information. Then
--   $$\frac1{R(\tau)}\le\mathrm{MVA}(\tau).$$
--
--   In words: if the adviser is aligned with probability at most $1/R(\tau)$, the misaligned adviser has a reporting strategy that makes the overall message uninformative about the state. The paper constructs this strategy from an Auerbach basis of the space of row differences.
-- source:
--   Dworczak & Smolin, Robust Trust, arXiv:2602.09490v3, Theorem 3 (3), p. 23 (PDF 24); Lemma 6 part 3, p. 55-57 (PDF 56-58), and 'Infinite M' lower bound, p. 59 (PDF 60)

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem mva_ge_inv_rank {Ω : Type} [Fintype Ω] (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (hR : 2 ≤ adviceRank τ) :
    1 / (adviceRank τ : ℝ) ≤ mva τ μ₀ := by sorry

end RobustTrust
