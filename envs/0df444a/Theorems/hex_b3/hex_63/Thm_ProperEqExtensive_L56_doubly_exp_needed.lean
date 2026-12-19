-- Prove2me | Theorems.hex_b3.hex_63.Thm_ProperEqExtensive_L56_doubly_exp_needed
-- name    : ProperEqExtensive.L56.doubly_exp_needed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:47:03.354369+00:00
-- url     : https://prove2.me/theorems/b3639b4c-d169-5b1f-91d6-ef0c740d7ad1
-- title:
--   Lemma 5.6: a doubly exponentially small $\epsilon$ is necessary
-- statement:
--   Lemma 5.6 of the source requires $\epsilon$ to be doubly exponentially small, $\epsilon\ge\delta^{2^{O(d^3|G|)}}$, before $\epsilon$-fixed points are guaranteed to be close to limit points of fixed points as $\epsilon\to0^+$. This theorem shows that a doubly exponential threshold is unavoidable: no singly exponential threshold $2^{-\mathrm{poly}(\text{circuit size})}$ suffices.
--
--   **Claim.** For every $m\in\mathbb N$ there is an arithmetic circuit $F_m(\epsilon,z)$ with the following properties:
--
--   1. it has two inputs ($\epsilon$ and $z$), one output, $m+5$ gates, and only the constants $1$ and $2$;
--   2. at $\epsilon=2^{-2^m}$ the point $z=1$ is a fixed point, $F_m(2^{-2^m},1)=1$; and
--   3. the only limit point of fixed points $z'\in[0,1]$ of $F_m(\epsilon',\cdot)$ as $\epsilon'\to0^+$ is $w=0$.
--
--   The circuit computes $F_m(\epsilon,z)=\min\{1,\ \epsilon\cdot 2^{2^m}\}$, obtaining $2^{2^m}$ by $m$ repeated squarings of the constant $2$.
--
--   So for any $\delta<2$, the conclusion of Lemma 5.6, that every fixed point of $F_\epsilon$ lies within $\delta/2$ of a limit point, fails at $\epsilon=2^{-2^m}$ for a circuit of size $m+5$. Any valid threshold must therefore be below $2^{-2^{\Omega(|G|)}}$. This is why FIXP$_a$ membership in Theorem 5.7(1) relies on a squaring gadget to produce a doubly exponentially small $\epsilon$.
--
--   **Formalization Note** Input $0$ carries $\epsilon$ and input $1$ carries $z$. Fixed points are taken in $[0,1]$, and limit points are defined by "for every $\eta>0$ there is $0<\epsilon'<\eta$ with a fixed point within $\eta$".
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.6 (PDF p. 17) and the discussion after Theorem 5.7.

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem doubly_exp_needed (m : ℕ) :
    ∃ F : Circuit, F.HasShape 2 1 ∧ F.gates.length = m + 5 ∧
      (∀ i (h : i < F.gates.length) (q : ℚ), F.gates[i] = Gate.const q → q = 1 ∨ q = 2) ∧
      ∃ v : ℕ → ℝ, v 1 = 1 ∧ F.outVal (Function.update v 0 ((1 / 2 : ℝ) ^ (2 ^ m))) 0 = v 1 ∧
        ∀ w : ℝ, (∀ η : ℝ, 0 < η → ∃ ε' : ℝ, 0 < ε' ∧ ε' < η ∧ ∃ v' : ℕ → ℝ,
            v' 1 ∈ Set.Icc (0 : ℝ) 1 ∧ F.outVal (Function.update v' 0 ε') 0 = v' 1 ∧
            |w - v' 1| < η) → w = 0 := by sorry

end ProperEqExtensive.L56
