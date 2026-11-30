-- Prove2me | Theorems.hex_c0.hex_be.Thm_ChenCapacityTerminals_Exact_Checks_ratio_certificate
-- name    : ChenCapacityTerminals.Exact.Checks.ratio_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:43:32.128874+00:00
-- url     : https://prove2.me/theorems/c0be43ad-afac-59b9-be52-c7917e27414b
-- title:
--   Ratio certificate: a negative minimum of $qf(Y)-pb(Y)$ gives a lower ratio, and a zero minimum certifies $p/q$ optimal
-- statement:
--   This is the certification principle behind the ratio computations of Appendix C of the source ("Computational checks"): "A separate implementation finds the minimum of $f(Y)/b(Y)$ over all positive-mass missed sets. For a candidate ratio $p/q$, one integer cut minimizes $qf(Y)-pb(Y)$. A negative optimum gives a strictly lower ratio and zero certifies optimality. It ... covers empty and zero-mass domains."
--
--   Let $G$ be a valid network with cut function $f$, let $r$ be a root and $b$ a vertex mass, and let $p$ and $q>0$ be reals. Consider the objective
--   $$
--   \Phi(Y)=q\,f(Y)-p\,b(Y)
--   $$
--   on rooted sink sides $Y$ (nonempty, avoiding $r$). Then:
--   1. if a positive-mass side $Y$ has $\Phi(Y)<0$, then $f(Y)/b(Y)<p/q$;
--   2. $\Phi\ge0$ on all rooted sides if and only if
--   $$
--   \frac pq\le\frac{f(Y)}{b(Y)}\qquad\text{for every rooted side with }b(Y)>0 ;
--   $$
--   3. a positive-mass side $Y_0$ with $f(Y_0)/b(Y_0)=p/q$ has $\Phi(Y_0)=0$; if moreover $\Phi\ge0$ on all rooted sides (so the minimum objective is zero), then $Y_0$ minimizes $f(Y)/b(Y)$ over positive-mass rooted sides.
--
--   Zero-mass sides need no separate treatment in item 2: their objective $qf(Y)$ is nonnegative because capacities are.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix C 'Computational checks', Terminal construction (p. 16): 'For a candidate ratio p/q, one integer cut minimizes qf(Y) - pb(Y). A negative optimum gives a strictly lower ratio and zero certifies optimality.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Checks

theorem ratio_certificate (G : Network) (hV : G.Valid) (r : ℕ) (b : ℕ → ℕ) (p q : ℝ) (hq : 0 < q) :
    -- a side with negative objective q f(Y) - p b(Y) has a strictly lower ratio than p/q ...
    (∀ Y, RootSide G r Y → 0 < mass b Y → q * cut G Y - p * mass b Y < 0 →
      cut G Y / mass b Y < p / q) ∧
    -- ... a nonnegative minimum objective is the same as p/q being a lower bound on all ratios
    -- of positive-mass sides (zero-mass sides have objective q f(Y) ≥ 0 automatically) ...
    ((∀ Y, RootSide G r Y → 0 ≤ q * cut G Y - p * mass b Y) ↔
      (∀ Y, RootSide G r Y → 0 < mass b Y → p / q ≤ cut G Y / mass b Y)) ∧
    -- ... and a positive-mass side of ratio exactly p/q has objective zero; if the minimum
    -- objective is zero (nonnegative), that side minimizes f(Y)/b(Y)
    (∀ Y₀, RootSide G r Y₀ → 0 < mass b Y₀ → cut G Y₀ / mass b Y₀ = p / q →
      q * cut G Y₀ - p * mass b Y₀ = 0 ∧
      ((∀ Y, RootSide G r Y → 0 ≤ q * cut G Y - p * mass b Y) →
        ∀ Y, RootSide G r Y → 0 < mass b Y → cut G Y₀ / mass b Y₀ ≤ cut G Y / mass b Y)) := by sorry

end ChenCapacityTerminals.Exact.Checks
