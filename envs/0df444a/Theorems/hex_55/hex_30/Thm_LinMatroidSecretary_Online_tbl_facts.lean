-- Prove2me | Theorems.hex_55.hex_30.Thm_LinMatroidSecretary_Online_tbl_facts
-- name    : LinMatroidSecretary.Online.tbl_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:56:42.444172+00:00
-- url     : https://prove2.me/theorems/5530c627-a841-43a9-ad2a-69fdcc5d3149
-- title:
--   The label-free table (µ_X, p_X) of Algorithm 1 on labelled sets
-- statement:
--   Algorithm 1 stores, for every set $X$ of observed elements, a pair $(\mu_X,p_X)$ that is computed from the vectors of $X$ listed in increasing value order (the fixed choice rule of §2.2). This statement reads that table on labelled subsets $X\subseteq R$ of a ground set $R$ with value order and vectors $v$, for sample size $k$.
--
--   1. If $|X|\le k$, then $\mu_X$ is the point mass at $\{0\}$ and $p_X\equiv 0$.
--   2. If $|X|>k$, then:
--      - $\mu_X$ is given by (2) from $p_X$ and the distributions $\mu_{X-e}$, $e\in X$:
--      $$\mu_X(U)=\frac1{|X|}\sum_{e\in X}\sum_{W\in\mathrm{supp}\,\mu_{X-e}}\mu_{X-e}(W)\bigl[(1-p_X(e,W))\mathbf 1[U=W]+p_X(e,W)\mathbf 1[U=W+\langle e\rangle]\bigr];$$
--      - $p_X(e,W)=0$ whenever $W\notin\mathrm{supp}\,\mu_{X-e}$;
--      - if $\mathrm{LP}(X)$ (built from the $\mu_{X-e}$) is feasible, then $p_X$ is a feasible solution of it;
--      - if $\mathrm{LP}(X)$ has a feasible solution with rational entries, then all entries of $p_X$ are rational;
--      - if $\mathrm{LP}(X)$ is infeasible, then $p_X\equiv0$.
--
--   This is the bookkeeping behind "the fixed choice rule ensures that $(\mu_Y,p_Y)$ depends only on $Y$ and the data revealed for its elements" in §2.2 and the induction of Lemma 3.
--
--   **Formalization Note** The table is computed on position-indexed sorted vector lists (`tbl`); `muSet`, `pSet` read it on a labelled set, with $p_X(e,\cdot)$ read at the rank of $e$ in $X$.
-- source:
--   K. Bérczi, S. Dughmi, V. Livanos, J. Soto, V. Verdugo, The Strong Secretary Conjecture is True for Linear Matroids, STOC 2027 submission #608, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/608.pdf, §2.2 (PDF p. 10), fixed choice rule, Algorithm 2 and Eq. (2)

import Mathlib
import Definitions.hex_4c.hex_88.Def_LinMatroidSecretary_Online_Algorithm

namespace LinMatroidSecretary.Online

/-- The label-free table of Algorithm 1, read on labelled sets `X ⊆ R`:
* for `|X| ≤ k`, `µ_X` is the point mass at `{0}` and `p_X = 0`;
* for `|X| > k`, `µ_X` is given by (2) from `p_X` and the `µ_{X−e}`; `p_X(e, W) = 0` off
  `supp µ_{X−e}`; `p_X` is a feasible solution of `LP(X)` whenever `LP(X)` is feasible, a rational
  one whenever `LP(X)` has a rational feasible solution, and `0` when `LP(X)` is infeasible. -/
theorem tbl_facts {F : Type*} [Field F] {d : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    (v : R → Fin d → F) (k : ℕ) (X : Finset R) :
    (X.card ≤ k → muSet v k X = Finsupp.single ⊥ 1 ∧ ∀ e W, pSet v k X e W = 0) ∧
    (k < X.card →
      muSet v k X = muY v X (fun e => muSet v k (X.erase e)) (pSet v k X) ∧
      (∀ e W, W ∉ (muSet v k (X.erase e)).support → pSet v k X e W = 0) ∧
      ((∃ p, LPFeasible v X k (fun e => muSet v k (X.erase e)) p) →
        LPFeasible v X k (fun e => muSet v k (X.erase e)) (pSet v k X)) ∧
      ((∃ p, LPFeasible v X k (fun e => muSet v k (X.erase e)) p ∧
          ∀ e W, ∃ q : ℚ, p e W = (q : ℝ)) →
        ∀ e W, ∃ q : ℚ, pSet v k X e W = (q : ℝ)) ∧
      (¬ (∃ p, LPFeasible v X k (fun e => muSet v k (X.erase e)) p) →
        ∀ e W, pSet v k X e W = 0)) := by sorry

end LinMatroidSecretary.Online
