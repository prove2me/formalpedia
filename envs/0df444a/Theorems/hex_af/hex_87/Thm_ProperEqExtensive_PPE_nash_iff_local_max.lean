-- Prove2me | Theorems.hex_af.hex_87.Thm_ProperEqExtensive_PPE_nash_iff_local_max
-- name    : ProperEqExtensive.PPE.nash_iff_local_max
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:38:36.656721+00:00
-- url     : https://prove2.me/theorems/af8710bc-2cf9-5711-9bf2-de0f04859e0f
-- title:
--   In a potential game, pure Nash equilibria are exactly local maxima of the potential
-- statement:
--   Let $\Gamma$ be an extensive-form game with an exact potential $\Phi$ on pure profiles, so that $u_i(a,s_{-i})-u_i(s)=\Phi(a,s_{-i})-\Phi(s)$ for every player $i$, pure profile $s$ and deviation $a$. Then a pure profile $s$ is a pure Nash equilibrium if and only if it is a local maximum of $\Phi$ with respect to unilateral deviations:
--
--   $$\Bigl(\forall i,a:\ u_i(a,s_{-i})\le u_i(s)\Bigr)\iff\Bigl(\forall i,a:\ \Phi(a,s_{-i})\le\Phi(s)\Bigr).$$
--
--   This is the reformulation of equilibrium computation in potential games as a local-search problem. The neighbourhood of a profile consists of its unilateral deviations, and the objective is the potential. It is the source of PLS membership for pure equilibria of potential games, the setting of Theorem 5.7(3).
--
--   **Formalization Note** The potential identity is the one in `EFG.IsPotential`, and utilities are those of `Γ.toVGame.toNF`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 5 (Theorem 5.7, potential games, PLS); Monderer-Shapley 1996.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.PPE

open ProperEqExtensive

theorem nash_iff_local_max (Γ : EFG) (Φ : (∀ i, ↥((Γ.T i).pure)) → ℝ)
    (hΦ : ∀ (i : Fin Γ.n) (s : ∀ i, ↥((Γ.T i).pure)) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) - Γ.toVGame.toNF.u i s =
        Φ (Function.update s i a) - Φ s)
    (s : ∀ i, ↥((Γ.T i).pure)) :
    (∀ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) ≤ Γ.toVGame.toNF.u i s) ↔
    (∀ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)), Φ (Function.update s i a) ≤ Φ s) := by sorry

end ProperEqExtensive.PPE
