-- Prove2me | Theorems.hex_77.hex_7c.Thm_MultidimBFM_cd_cap_dichotomy
-- name    : MultidimBFM.cd_cap_dichotomy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:17:29.343459+00:00
-- url     : https://prove2.me/theorems/777cdee7-e9cc-5afc-9a00-0b5aefa8558b
-- title:
--   Constrained demand answers: affordable and near-optimal, or worth more than the optimum
-- statement:
--   This is the first inequality in the proof of Theorem 8.1 (§8.1), together with what it says about the cost of a constrained demand answer.
--
--   **Setting.** Let $c(S)=\sum_i c_i(S\cap G_i)$ be a total cost built from normalized monotone cost functions. Fix a budget $B\ge0$, a price $\kappa>0$, a cap $\mathrm{Val}$ and $A\subseteq U$, and put $V^*(A)=\max\{v(S):S\subseteq A,\ c(S)\le B\}$. Let
--
--   $$S\in\arg\max\{v(T)-\kappa\,c(T):T\subseteq A,\ v(T)\le\mathrm{Val}\}.$$
--
--   **Claim.** If $V^*(A)\le\mathrm{Val}$, then
--
--   $$v(S)-\kappa\,c(S)\ \ge\ V^*(A)-\kappa B .$$
--
--   Consequently exactly one of the following holds:
--
--   1. $S$ is affordable, $c(S)\le B$, and $v(S)\ge V^*(A)-\kappa B$;
--   2. $S$ is not affordable, $c(S)>B$, and $v(S)>V^*(A)$.
--
--   **Use.** The second alternative shows that an unaffordable answer certifies the strict upper bound $V^*(A)<v(S)$. So a cap $\mathrm{Val}\ge V^*(A)$ can be lowered below $v(S)$ without dropping below $V^*(A)$. If no set has value in $(V^*(A),\mathrm{Val}]$, the second alternative is impossible, and the answer is affordable and nearly optimal for small $\kappa$.
-- source:
--   Multidimensional Budget-Feasible Mechanism Design (mission resource), §8.1, proof of Theorem 8.1, p. 36: the bound v(S*) − κ c(S*) ≥ OPT − κB

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

theorem cd_cap_dichotomy {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (v : Finset (Fin n) → ℝ)
    (B κ Val : ℝ) (hB : 0 ≤ B) (hκ : 0 < κ) (A S : Finset (Fin n))
    (hS : IsCDemandMax owner v c A κ Val S) (hVal : vStar owner v B c A ≤ Val) :
    v S - κ * totalCost owner c S ≥ vStar owner v B c A - κ * B ∧
    ((totalCost owner c S ≤ B ∧ vStar owner v B c A - κ * B ≤ v S) ∨
      (B < totalCost owner c S ∧ vStar owner v B c A < v S)) := by sorry

end MultidimBFM
