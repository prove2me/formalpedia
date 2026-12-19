-- Prove2me | Theorems.hex_8f.hex_e3.Thm_ProperEqExtensive_Sec5_no_pure_proper_without_potential
-- name    : ProperEqExtensive.Sec5.no_pure_proper_without_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:37:53.854115+00:00
-- url     : https://prove2.me/theorems/8fe3011d-f03f-5000-b77c-f3a4be6997b4
-- title:
--   Without a potential, pure proper equilibria may not exist
-- statement:
--   The exact-potential hypothesis cannot be dropped from the existence of pure proper equilibria in potential games, which is the existence half of Theorem 5.7(3).
--
--   **Claim.** There is a two-player game $G$ with two strategies per player such that
--
--   1. $G$ has no exact potential: no function $\Phi:\{0,1\}^2\to\mathbb R$ satisfies $u_i(a,s_{-i})-u_i(s)=\Phi(a,s_{-i})-\Phi(s)$ for every player $i$, profile $s$ and deviation $a$;
--   2. no pure strategy profile $s$ is a proper equilibrium of $G$.
--
--   The witness is matching pennies:
--
--   $$
--   u_0(s)=\begin{cases}1 & s_0=s_1\\ -1 & s_0\neq s_1\end{cases},\qquad u_1(s)=-u_0(s).
--   $$
--
--   The theorem marks the boundary of the potential-game results in Section 5. Every finite potential game has a pure proper equilibrium, found by local search over Kohlberg–Mertens rankings. Without a potential, even the existence of a pure proper equilibrium can fail, so a proper equilibrium has to be mixed in general.
--
--   **Formalization Note** Proper equilibrium is the platform's `NFGame.IsProperEq` (Definition 2.4). A pure profile is encoded by the point masses `pureMixed (s i)`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3) (PDF p. 17-18) and Definition 2.4; matching pennies as the standard example.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec5

open ProperEqExtensive Classical

theorem no_pure_proper_without_potential :
    ∃ G : NFGame (Fin 2) (fun _ => Fin 2),
      ¬ (∃ Φ : (Fin 2 → Fin 2) → ℝ, ∀ i s a,
          G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s) ∧
      ∀ s : Fin 2 → Fin 2, ¬ G.IsProperEq (fun i => pureMixed (s i)) := by sorry

end ProperEqExtensive.Sec5
