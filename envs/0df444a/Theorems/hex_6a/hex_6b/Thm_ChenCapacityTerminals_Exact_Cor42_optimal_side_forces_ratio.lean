-- Prove2me | Theorems.hex_6a.hex_6b.Thm_ChenCapacityTerminals_Exact_Cor42_optimal_side_forces_ratio
-- name    : ChenCapacityTerminals.Exact.Cor42.optimal_side_forces_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:26:43.043461+00:00
-- url     : https://prove2.me/theorems/6a6bc137-b7be-5fe4-8927-df7c972f3f7a
-- title:
--   Corollary 4.2 remark: an optimal sink side of mass $b(S)$ forces $R\ge b(S)$
-- statement:
--   This is the closing remark of Corollary 4.2 of the source, together with the inequality used in its proof, on the mission's networks. The proof uses "$f(X)\ge\lambda b(X)/R$ for all $X$". The remark after it reads: "An optimal sink side of mass $b(S)$ forces $R\ge b(S)$."
--
--   Let $G$ be a directed network with root $r$ and vertex weights $b$, and write $b(X)=\sum_{v\in X}b(v)$. Let $S$ be an optimal rooted sink side with value $\lambda=f(S)>0$. Suppose $R$ bounds the ratio
--   $$
--   \frac{\lambda\,b(X)}{f(X)}
--   $$
--   in the sense that $\lambda\,b(X)\le R\,f(X)$ for every rooted sink side $X$ (nonempty, inside $V$, avoiding $r$). In particular this holds for $R=\max_X \lambda b(X)/f(X)$. Then:
--   1. the ratio at $S$ equals its mass: $\lambda b(S)/f(S)=b(S)$;
--   2. $b(S)\le R$;
--   3. if $R>0$, then $f(X)\ge \lambda b(X)/R$ for every rooted sink side $X$.
--
--   So instances with a heavy optimal side have a large $R$, which explains why all-terminal batching without pinning can be expensive.
--
--   **Formalization Note.** Optimality is the mission predicate `OptimalRoot`, rooted sides are `RootSide`, and $b(X)$ is `mass b X`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.2, Corollary 4.2 and its proof ('f(X) >= lambda b(X)/R for all X') and the following paragraph ('An optimal sink side of mass b(S) forces R >= b(S).').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Cor42

theorem optimal_side_forces_ratio (G : Network) (r : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) (hS : OptimalRoot G r S)
    (hpos : 0 < cut G S) (R : ℝ)
    -- R bounds every ratio λ b(X) / f(X) over rooted sides, with λ = f(S)
    (hR : ∀ X, RootSide G r X → cut G S * (mass b X : ℝ) ≤ R * cut G X) :
    -- the ratio at the optimal side S equals its mass b(S), so R ≥ b(S) ...
    cut G S * (mass b S : ℝ) / cut G S = mass b S ∧ (mass b S : ℝ) ≤ R ∧
    -- ... and every rooted side satisfies f(X) ≥ λ b(X) / R
    (0 < R → ∀ X, RootSide G r X → cut G S * (mass b X : ℝ) / R ≤ cut G X) := by sorry

end ChenCapacityTerminals.Exact.Cor42
