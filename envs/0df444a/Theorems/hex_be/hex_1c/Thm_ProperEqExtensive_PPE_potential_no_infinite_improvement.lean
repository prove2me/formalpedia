-- Prove2me | Theorems.hex_be.hex_1c.Thm_ProperEqExtensive_PPE_potential_no_infinite_improvement
-- name    : ProperEqExtensive.PPE.potential_no_infinite_improvement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:31:34.479488+00:00
-- url     : https://prove2.me/theorems/be1c4d45-f2e0-5ddc-9909-cbe3a42e8351
-- title:
--   Potential games have the finite improvement property
-- statement:
--   Let $\Gamma$ be an extensive-form game with an exact potential $\Phi$ on pure profiles, that is, $u_i(a,s_{-i})-u_i(s)=\Phi(a,s_{-i})-\Phi(s)$ for all $i$, $s$ and $a$. Then there is no infinite improvement path. There is no infinite sequence of pure profiles $s^{(0)},s^{(1)},\dots$ in which each $s^{(t+1)}=(a,s^{(t)}_{-i})$ is a unilateral deviation of some player $i$ that strictly increases that player's utility,
--
--   $$u_i\bigl(s^{(t)}\bigr)<u_i\bigl(s^{(t+1)}\bigr).$$
--
--   This is the finite improvement property of Monderer and Shapley. Better-response dynamics always terminates, and it terminates exactly at pure Nash equilibria. It is the reason equilibrium computation in potential games is a local-search problem, and the basis of PLS membership arguments for potential games such as Theorem 5.7(3).
--
--   **Formalization Note** The potential hypothesis is `EFG.IsPotential`, and utilities are those of `Γ.toVGame.toNF`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 5 (Theorem 5.7, potential games); Monderer-Shapley 1996, Lemma 2.3 (finite improvement property).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.PPE

open ProperEqExtensive

theorem potential_no_infinite_improvement (Γ : EFG) (hΓ : Γ.IsPotential) :
    ¬ ∃ s : ℕ → ∀ i, ↥((Γ.T i).pure), ∀ t, ∃ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)),
      s (t + 1) = Function.update (s t) i a ∧
        Γ.toVGame.toNF.u i (s t) < Γ.toVGame.toNF.u i (s (t + 1)) := by sorry

end ProperEqExtensive.PPE
