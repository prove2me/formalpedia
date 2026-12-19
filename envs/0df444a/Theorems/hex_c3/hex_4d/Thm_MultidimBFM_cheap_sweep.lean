-- Prove2me | Theorems.hex_c3.hex_4d.Thm_MultidimBFM_cheap_sweep
-- name    : MultidimBFM.cheap_sweep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:32:32.269364+00:00
-- url     : https://prove2.me/theorems/c34dd7d8-d3d5-5a1b-8098-b915e60fb1b4
-- title:
--   A capped constrained demand query finds a cheap good set (Thm 8.1, corrected)
-- statement:
--   This is the second ingredient of a corrected proof of Theorem 8.1 (§8.1): a capped constrained demand query finds a cheap good set.
--
--   **Setting.** Let $c$ be a total cost built from normalized monotone cost functions. Fix $B>0$ and $0<\delta\le 1$. Let $Z\subseteq A$ satisfy $c(Z)\le B/2$ and $v(Z)>0$, and let the cap $w$ satisfy
--
--   $$v(Z)\ \le\ w\ \le\ (1+\delta)\,v(Z).$$
--
--   Let $S$ be a constrained demand set at price $\kappa=2\delta w/B$ and cap $w$:
--
--   $$S\in\arg\max\{v(T)-\kappa\,c(T):T\subseteq A,\ v(T)\le w\}.$$
--
--   **Claim.** $S$ is affordable, $c(S)\le B$, and
--
--   $$v(S)\ \ge\ \bigl(1-\delta(1+\delta)\bigr)\,v(Z).$$
--
--   **Role.** Every unaffordable candidate scores below $w-2\delta w$, while $Z$ scores at least $v(Z)-\delta w$. So whatever the tie-breaking, the answer is affordable. Scanning caps on a geometric grid therefore recovers any cheap set up to a factor $1+O(\delta)$.
-- source:
--   Multidimensional Budget-Feasible Mechanism Design (mission resource), §8.1, Theorem 8.1 (p. 35–36): (2+ε)-approximation of max{v(S): c(S) ≤ B} for XOS v and superadditive c with constrained demand queries — corrected argument replacing the step that needs subadditive c

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

theorem cheap_sweep {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i))
    (v : Finset (Fin n) → ℝ) (B δ w : ℝ) (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (A S Z : Finset (Fin n)) (hZA : Z ⊆ A) (hZc : totalCost owner c Z ≤ B / 2) (hvpos : 0 < v Z)
    (hZw : v Z ≤ w) (hwZ : w ≤ (1 + δ) * v Z)
    (hS : IsCDemandMax owner v c A (2 * δ * w / B) w S) :
    totalCost owner c S ≤ B ∧ (1 - δ * (1 + δ)) * v Z ≤ v S := by sorry

end MultidimBFM
