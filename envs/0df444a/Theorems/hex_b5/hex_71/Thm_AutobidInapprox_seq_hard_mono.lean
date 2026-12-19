-- Prove2me | Theorems.hex_b5.hex_71.Thm_AutobidInapprox_seq_hard_mono
-- name    : AutobidInapprox.seq_hard_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:50:30.488674+00:00
-- url     : https://prove2.me/theorems/b571b87b-ff36-5e7e-a0d9-f54856ac2fb5
-- title:
--   Sequence hardness is monotone in the approximation factor
-- statement:
--   Theorems 4.5 and 4.9 assert NP-hardness of approximating the revenue, resp. the welfare, of autobidding sequences within a factor $e/(e-1)-\varepsilon$, resp. $2e/(2e-1)-\varepsilon$, for every constant $\varepsilon>0$. This lemma records the monotonicity behind that formulation: hardness within a factor $\rho$ implies hardness within every smaller factor.
--
--   Let $\rho'\le\rho$ and let $\beta$ be a slack parameter. Then:
--
--   1. if it is NP-hard to approximate the revenue of second-price sequences satisfying the $\beta$-approximate time-average RoS constraints within a factor $\rho$ (in the gap form of `SeqRevenueHard`), then the same holds within the factor $\rho'$;
--
--   2. for all $\alpha,\mu$, if it is NP-hard to approximate the welfare of $(\alpha,\beta,\mu)$-approximate responsive learning sequences within $\rho$ (`SeqWelfareHard`), then the same holds within $\rho'$.
--
--   In the gap formulation, a YES instance has, for every horizon $T$, a sequence with average objective at least $\max\{1,\rho\}\,s$, and a NO instance has every sequence below $s$. Lowering $\rho$ to $\rho'$ only weakens the YES requirement, since $\max\{1,\rho'\}\,s\le\max\{1,\rho\}\,s$ for $s>0$. The same threshold $s$ and the same reductions therefore witness hardness at $\rho'$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Theorems 4.5 (p. 20) and 4.9 (p. 22): hardness within e/(e-1) - eps, resp. 2e/(2e-1) - eps, for any constant eps > 0

import Mathlib
import Definitions.hex_e4.hex_cb.Def_AutobidInapprox_SeqProblems

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Hardness is monotone in the approximation factor** (arXiv:2602.09110v1, Theorems 4.5 and 4.9,
pp. 20-22: hardness "within a factor of `e/(e−1) − ε`", resp. `2e/(2e−1) − ε`, for any constant
`ε > 0`). NP-hardness of approximating the revenue (resp. welfare) of sequences within a factor `ρ`
implies NP-hardness within every smaller factor `ρ' ≤ ρ`, for the same slack parameters. -/
theorem seq_hard_mono (ρ ρ' β : ℝ) (hρ : ρ' ≤ ρ) :
    (SeqRevenueHard ρ β → SeqRevenueHard ρ' β) ∧
      (∀ α μ : ℝ, SeqWelfareHard ρ α β μ → SeqWelfareHard ρ' α β μ) := by
  sorry

end AutobidInapprox
