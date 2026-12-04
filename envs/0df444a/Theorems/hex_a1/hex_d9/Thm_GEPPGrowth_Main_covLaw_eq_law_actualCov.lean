-- Prove2me | Theorems.hex_a1.hex_d9.Thm_GEPPGrowth_Main_covLaw_eq_law_actualCov
-- name    : GEPPGrowth.Main.covLaw_eq_law_actualCov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T15:15:39.140211+00:00
-- url     : https://prove2.me/theorems/a1d99b4c-04f6-57ca-80cb-7544d8214537
-- title:
--   Coupling — the covariance process has the law of the covariance computed from actual GEPP on a Gaussian matrix
-- statement:
--   The paper analyses Gaussian elimination with partial pivoting (GEPP) on an $n\times n$ matrix $A$ with independent $N(0,1)$ entries through the *covariance process* of §3: $\Sigma^{(1)}=I_n$, and $\Sigma^{(k+1)}$ is obtained from $\Sigma^{(k)}$ by sampling $y\sim N(0,\Sigma^{(k)})$, choosing the pivot $i=\arg\max_j|y[j]|$, setting $r=y/y[i]$ and
--
--   $$
--   \Sigma^{(k+1)}=\Pi_1P_{1,i}(I-re_i^\top)\Sigma^{(k)}(I-e_ir^\top)P_{1,i}^\top\Pi_1^\top .
--   $$
--
--   On the other hand, running GEPP on $A$ produces at each step an actual pivot column $y^{(k)}(A)$ of the residual matrix, and applying the same deterministic update with these actual columns, starting from $I_n$, gives a matrix $\Sigma^{(k)}_{\mathrm{act}}(A)$.
--
--   **Statement.** For every $n$ and every number of steps $t<n$, the law of $\Sigma^{(t+1)}_{\mathrm{act}}(A)$ under the standard Gaussian matrix $A$ equals the law of $\Sigma^{(t+1)}$ in the covariance process:
--
--   $$
--   \mathrm{Law}_{A\sim N(0,1)^{n\times n}}\big(\Sigma^{(t+1)}_{\mathrm{act}}(A)\big)=\mathrm{Law}\big(\Sigma^{(t+1)}\big).
--   $$
--
--   This is the coupling that lets every probability statement about the covariance process (Propositions 4.14 and 4.15, and the main theorem) be transferred to the actual execution of GEPP. The paper uses it implicitly, as a consequence of Proposition 3.1; no numbered result states it. It was pointed out by domodus that the formal proofs of Propositions 4.14, 4.15 and of the main theorem each prove this coupling privately (by induction from the residual law of Lemma 4.13); this statement makes it citable.
--
--   Formalization Note. The covariance state is stored as a zero-padded infinite array, of which only the leading $(n-t)\times(n-t)$ block is used at time $t$ (time $t$ corresponds to the paper's $\Sigma^{(t+1)}$). The statement is the equality of measures `(gaussianMatrix n n).map (fun A => actualCov A t) = covLaw n t` for `t < n`; the case `t = n` (all columns eliminated) is not included.
-- source:
--   Daniel Spielman, Xifan Yu, STOC 2027 submission #1176 (October 2026), §3 (covariance process), printed p.7, PDF p.8; used in the proofs of Propositions 4.14, 4.15 and Theorem 1.1

import Definitions.hex_33.hex_eb.Def_GEPPGrowth_Main_Process
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix
noncomputable section

namespace GEPPGrowth.Main

/-- Coupling between the covariance process and actual GEPP (used in the proofs of
Propositions 4.14, 4.15 and Theorem 1.1; the paper introduces the process in §3, printed p.7).
For a standard Gaussian matrix `A` and every time `t < n`, the covariance state computed from the
actual pivot columns of GEPP on `A` has exactly the law `covLaw n t` of the covariance process. -/
theorem covLaw_eq_law_actualCov (n t : ℕ) (ht : t < n) :
    (GaussianMatrix.gaussianMatrix n n).map (fun A => actualCov A t) = covLaw n t := by sorry

end GEPPGrowth.Main
