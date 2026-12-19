-- Prove2me | Theorems.hex_63.hex_91.Thm_ProperEqExtensive_Sec2_def24_printed_reversed
-- name    : ProperEqExtensive.Sec2.def24_printed_reversed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:28:12.120265+00:00
-- url     : https://prove2.me/theorems/639157a2-eccf-57af-83ed-bf0401e6bc94
-- title:
--   Definition 2.4 as printed: limits of printed-$\epsilon$-proper equilibria need not be Nash
-- statement:
--   Definition 2.4 of the source, read literally with its printed inequality, does not define proper equilibrium: limits of "proper" equilibria in the printed sense need not even be Nash equilibria.
--
--   As printed, a fully mixed strategy $\lambda_i$ is called an $\epsilon$-proper best response to $\lambda_{-i}$ if for all pure strategies $s_i,s_i'\in S_i$,
--
--   $$
--   u_i(s_i,\lambda_{-i})<u_i(s_i',\lambda_{-i})\ \Longrightarrow\ \lambda_i(s_i')\le\epsilon\cdot\lambda_i(s_i),
--   $$
--
--   so that the **better** strategy $s_i'$ is the one forced to have small probability. Definition 2.5 then calls $\lambda^*$ a proper equilibrium if it is a limit of $\epsilon^{(t)}$-proper equilibria $\lambda^{(t)}$ with $\epsilon^{(t)}\to0$.
--
--   **Claim.** There is a one-player normal-form game with two pure strategies, a sequence of fully mixed profiles $\lambda^{(t)}$ and positive numbers $\epsilon^{(t)}\to 0$ such that
--
--   1. each $\lambda^{(t)}$ satisfies the printed condition of Definition 2.4 with $\epsilon=\epsilon^{(t)}$;
--   2. $\lambda^{(t)}\to\lambda^*$;
--   3. $\lambda^*$ is **not** a Nash equilibrium.
--
--   Concretely: the single player has actions $0$ and $1$ with payoffs $u(0)=1$, $u(1)=0$; take $\epsilon^{(t)}=1/(t+2)$, $\lambda^{(t)}=\big(\tfrac{\epsilon^{(t)}}{1+\epsilon^{(t)}},\tfrac{1}{1+\epsilon^{(t)}}\big)$, and $\lambda^*=(0,1)$, the profile that plays the strictly worse action.
--
--   This shows that the implication in Definition 2.4 is a typo: the intended (and standard, Myerson 1978) condition is $u_i(s_i,\lambda_{-i})<u_i(s_i',\lambda_{-i})\Rightarrow\lambda_i(s_i)\le\epsilon\cdot\lambda_i(s_i')$, which is the direction used in Definition 3.1 and in the platform definition `IsEpsProperBR`.
--
--   **Formalization Note** The printed condition is written out inline (rather than through `IsEpsProperBR`, which uses the corrected direction); `devUtil i s π` is $u_i(s,\lambda_{-i})$, `IsFullyMixed` is full support plus summing to one, and `IsNash` is Definition 2.2, all from the platform definition `ProperEqExtensive_Game`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2, p. 5 (PDF p. 7), Definition 2.4 (printed implication u_i(s_i,λ_{-i}) < u_i(s'_i,λ_{-i}) ⇒ λ_i(s'_i) ≤ ε·λ_i(s_i)) together with Definition 2.5; compare Definition 3.1.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive Filter Topology

theorem def24_printed_reversed :
    ∃ (G : NFGame (Fin 1) (fun _ => Fin 2)) (πt : ℕ → ∀ _ : Fin 1, Fin 2 → ℝ) (εt : ℕ → ℝ)
      (πs : ∀ _ : Fin 1, Fin 2 → ℝ),
      (∀ t, 0 < εt t) ∧ Tendsto εt atTop (𝓝 0) ∧ Tendsto πt atTop (𝓝 πs) ∧
      (∀ t, ∀ i, IsFullyMixed (πt t i) ∧ ∀ s s' : Fin 2,
        G.devUtil i s (πt t) < G.devUtil i s' (πt t) → πt t i s' ≤ εt t * πt t i s) ∧
      ¬ G.IsNash πs := by sorry

end ProperEqExtensive.Sec2
