-- Prove2me | Theorems.hex_7c.hex_93.Thm_DerivativeChainPrefixLaws_actual_source_raw_covariance_budget
-- name    : DerivativeChainPrefixLaws.actual_source_raw_covariance_budget
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:10:33.385742+00:00
-- url     : https://prove2.me/theorems/7c9389d3-8d94-59a0-8a57-46fbc9aebf2f
-- title:
--   Simultaneous diagonalization and covariance budget for a derivative tower
-- statement:
--   **Setting.** Let $a=(a_0,\dots,a_n)$ be complex numbers, repeats allowed, and $p=\prod_i(X-a_i)$, with centroid $\bar a=\frac1{n+1}\sum_i a_i$. A *uniform derivative tower* of $a$ is a family of rows $r_k\in\mathbb C^{k+1}$ with $r_n=a$ such that, for every $k<n$, $r_k$ lists the roots of the derivative of $\prod_i(X-r_{k+1,i})$ with multiplicity, and there is a nonnegative matrix $K_k$ with unit row sums, $\sum_jK_k(i,j)\,r_{k+1,j}=r_{k,i}$ and $\frac1{k+1}\sum_iK_k(i,j)=\frac1{k+2}$.
--
--   Let $\Sigma_k=\frac1{k+1}\sum_iv_{k,i}v_{k,i}^{\mathsf T}$, where $v_{k,i}\in\mathbb R^2$ is the real vector of $r_{k,i}-\bar a$.
--
--   **Claim.** There are a uniform derivative tower of $a$ with $r_{0,0}=\bar a$, one orthogonal matrix $U$, the number $c=|r_{1,0}-\bar a|^2$ and numbers $b_k$ with:
--
--   1. for each $k\le n$ there is $s_k\ge0$ with $U^{\mathsf T}\Sigma_kU=\mathrm{diag}(kc+s_k,\,s_k)$;
--   2. for each $k<n$, $b_k\ge0$ and $U^{\mathsf T}(\Sigma_{k+1}-\Sigma_k)U=\mathrm{diag}(c+b_k,\,b_k)$;
--   3. if $n>0$, $c=\frac1n\Big|\frac1{n+1}\sum_i(a_i-\bar a)^2\Big|$;
--   4. $\displaystyle\sum_{k<n}b_k=\tfrac12\Big(\frac1{n+1}\sum_j|a_j-\bar a|^2-\Big|\frac1{n+1}\sum_j(a_j-\bar a)^2\Big|\Big).$
-- source:
--   Derivative-chain formalization, Lean module UniformRawCovarianceBudget (October 2026).

import Mathlib
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_8d.hex_71.Def_DerivativeChainContinuation_Covariance
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.actual_source_raw_covariance_budget (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (U : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (b : ℕ → ℝ),
      r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧ r 0 0=complexCentroid a ∧
      U.transpose*U=1 ∧ U*U.transpose=1 ∧ c=‖r 1 0-r 0 0‖^2 ∧ 0 ≤ c ∧
      (0<n → c=‖holomorphicMoment (fun i => a i-complexCentroid a)‖/(n:ℝ)) ∧
      (∀ k≤n,∃ s : ℝ,0 ≤ s ∧ U.transpose*uniformRowCovariance r k*U=
        diagonal ![(k:ℝ)*c+s,s]) ∧
      (∀ k<n,0 ≤ b k ∧ U.transpose*(uniformRowCovariance r (k+1)-uniformRowCovariance r k)*U=
        diagonal ![c+b k,b k]) ∧
      (∑ k ∈ Finset.range n,b k)=
        ((∑ j : Fin (n+1),(n+1:ℝ)⁻¹*‖a j-complexCentroid a‖^2)-
          ‖∑ j : Fin (n+1),(((n+1:ℝ)⁻¹:ℝ):ℂ)*(a j-complexCentroid a)^2‖)/2 := by sorry
