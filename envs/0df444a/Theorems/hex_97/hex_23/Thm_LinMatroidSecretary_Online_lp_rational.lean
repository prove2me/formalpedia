-- Prove2me | Theorems.hex_97.hex_23.Thm_LinMatroidSecretary_Online_lp_rational
-- name    : LinMatroidSecretary.Online.lp_rational
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:56:32.6352+00:00
-- url     : https://prove2.me/theorems/97233266-1da2-404f-bdfa-1af91b11d423
-- title:
--   LP(Y) has a rational feasible solution when feasible
-- statement:
--   Let $F$ be a finite field, $v:\iota\to F^d$ a vector family on a finite totally ordered index set, $Y\subseteq\iota$, $k\in\mathbb N$, and let $(\mu_e)_{e\in\iota}$ be finitely supported real weights on the subspaces of $F^d$ (playing the role of $\mu_{Y-e}$). Suppose every weight $\mu_e(W)$ with $e\in Y$ is rational. If $\mathrm{LP}(Y)$ of §2.2,
--   $$0\le p(e,W)\le1,\quad p(e,W)=0\ \text{if } e\notin\mathrm{OPT}(Y)\text{ or } e\in W,\quad \mathbb E_{W\sim\mu_e}[p(e,W)]=\tfrac{k}{|Y|-1}\ (e\in\mathrm{OPT}(Y)),\quad g_p(L)\le0\ (L\le\langle Y\rangle),$$
--   is feasible, then it has a feasible solution all of whose entries are rational.
--
--   This is the step "LP(X) has rational coefficients, so it admits a rational feasible solution" in the proof of Lemma 3 (v): the LP has finitely many variables $p(e,W)$, $W\in\mathrm{supp}\,\mu_e$, finitely many constraints (a finite field has finitely many subspaces), and rational coefficients.
-- source:
--   K. Bérczi, S. Dughmi, V. Livanos, J. Soto, V. Verdugo, The Strong Secretary Conjecture is True for Linear Matroids, STOC 2027 submission #608, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/608.pdf, §2.2 proof of Lemma 3 (v) (PDF p. 11)

import Mathlib
import Definitions.hex_7b.hex_62.Def_LinMatroidSecretary_Online_DimensionLP

namespace LinMatroidSecretary.Online

/-- Over a finite field, if all the weights of the distributions `µ_{Y−e}` are rational, then
`LP(Y)` (finitely many variables and constraints, rational coefficients) has a rational feasible
solution as soon as it is feasible. -/
theorem lp_rational {F : Type*} [Field F] [Fintype F] {d : ℕ} {ι : Type*} [Fintype ι]
    [LinearOrder ι] (v : ι → Fin d → F) (Y : Finset ι) (k : ℕ) (μ : ι → Dist F d)
    (hμ : ∀ e ∈ Y, ∀ W, ∃ q : ℚ, μ e W = (q : ℝ))
    (h : ∃ p : ι → Submodule F (Fin d → F) → ℝ, LPFeasible v Y k μ p) :
    ∃ p : ι → Submodule F (Fin d → F) → ℝ, LPFeasible v Y k μ p ∧
      ∀ e W, ∃ q : ℚ, p e W = (q : ℝ) := by sorry

end LinMatroidSecretary.Online
