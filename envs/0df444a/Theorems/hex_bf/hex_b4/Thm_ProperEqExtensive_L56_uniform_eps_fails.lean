-- Prove2me | Theorems.hex_bf.hex_b4.Thm_ProperEqExtensive_L56_uniform_eps_fails
-- name    : ProperEqExtensive.L56.uniform_eps_fails
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:37:14.171743+00:00
-- url     : https://prove2.me/theorems/bfb4168e-0c31-5800-9133-ffbb04db75ce
-- title:
--   Lemma 5.6: the tolerance $\epsilon'$ must depend on $\epsilon$
-- statement:
--   Lemma 5.6 of the source states: for any $\delta>0$ and sufficiently small $\epsilon,\epsilon'$ (above a doubly exponential threshold), any $\epsilon'$-almost fixed point of $F_\epsilon$ is $\delta$-close to a limit point of fixed points of $F_{\epsilon''}$ as $\epsilon''\to0^+$. This theorem shows that the tolerance $\epsilon'$ cannot be chosen independently of $\epsilon$: it must shrink with $\epsilon$.
--
--   **Claim.** Let $F_\epsilon(x)=x-\epsilon x$ on the domain $[0,1]$; this is a circuit with one multiplication and one subtraction gate. Let $\delta<1$. There are **no** thresholds $\epsilon_0,\epsilon'_0>0$ with the following property: for all $0<\epsilon\le\epsilon_0$, all $0<\epsilon'\le\epsilon'_0$, and every $x\in[0,1]$ with $|F_\epsilon(x)-x|\le\epsilon'$, there is a point $w$ such that
--
--   1. $w$ is a limit point of fixed points: for every $\eta>0$ there are $0<\epsilon''<\eta$ and a fixed point $x''\in[0,1]$ of $F_{\epsilon''}$ with $|w-x''|<\eta$; and
--   2. $|x-w|\le\delta$.
--
--   For $\epsilon''>0$ the only fixed point of $F_{\epsilon''}$ is $0$, so the only limit point is $w=0$. Yet $x=1$ is an $\epsilon$-almost fixed point of $F_\epsilon$, and taking $\epsilon'=\epsilon$ is allowed by the uniform reading. The quantitative statement therefore needs $\epsilon'$ to depend on $\epsilon$ (for instance, $\epsilon'$ much smaller than $\epsilon$), as in the qualitative version where $\epsilon'$ is chosen after $\epsilon$. The application to FIXP$_a$ in Theorem 5.7(1) uses exact fixed points, so it is not affected.
--
--   **Formalization Note** Input $0$ of the circuit carries $\epsilon$ and input $1$ carries $x$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.6 (PDF p. 17).

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem uniform_eps_fails :
    ∃ F : Circuit, F.HasShape 2 1 ∧ ∀ δ : ℝ, δ < 1 →
      ¬ ∃ ε₀ ε'₀ : ℝ, 0 < ε₀ ∧ 0 < ε'₀ ∧ ∀ ε ε' : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ε' → ε' ≤ ε'₀ →
        ∀ x : ℕ → ℝ, x 1 ∈ Set.Icc (0 : ℝ) 1 → |F.outVal (Function.update x 0 ε) 0 - x 1| ≤ ε' →
          ∃ w : ℝ, (∀ η : ℝ, 0 < η → ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < η ∧ ∃ x'' : ℕ → ℝ,
              x'' 1 ∈ Set.Icc (0 : ℝ) 1 ∧ F.outVal (Function.update x'' 0 ε'') 0 = x'' 1 ∧
              |w - x'' 1| < η) ∧ |x 1 - w| ≤ δ := by sorry

end ProperEqExtensive.L56
