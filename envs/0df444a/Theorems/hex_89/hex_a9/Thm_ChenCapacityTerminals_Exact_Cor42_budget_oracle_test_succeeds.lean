-- Prove2me | Theorems.hex_89.hex_a9.Thm_ChenCapacityTerminals_Exact_Cor42_budget_oracle_test_succeeds
-- name    : ChenCapacityTerminals.Exact.Cor42.budget_oracle_test_succeeds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:58:06.956489+00:00
-- url     : https://prove2.me/theorems/89a95c90-faf9-43e7-9920-9877f9ae715d
-- title:
--   Corollary 4.2: at budget $p\ge 2R$ the one-oracle-call conditioning test saturates
-- statement:
--   This is the success step in the proof of Corollary 4.2 of the source, with the one-flow test made by a lawful exact oracle: "At each budget and each of the dyadic scales from Section 4, ask the one-flow test whether the uncontracted graph is conditioned at rate $U/p$ ... At a scale with $L\le\lambda<U$ we have $U\le 2\lambda$. The test therefore succeeds as soon as $p\ge 2R$, since $f(X)\ge\lambda b(X)/R$ for all $X$."
--
--   Let $O$ be a lawful exact oracle, let $G$ be a valid loopless directed network on $V$ with root $r\in V$, let $b$ be integer masses, and let $z\notin V$ be fresh. Let $\lambda>0$ and $R\ge1$ satisfy:
--   1. $\lambda\le f(X)$ for every rooted sink side $X$;
--   2. $\lambda\,b(X)\le R\,f(X)$ for every rooted sink side $X$.
--
--   Let $0\le U\le 2\lambda$ and $p\ge 2R$, and let $T$ be the test network: $G$ plus the supersink $z$ with an arc $v\to z$ of capacity $(U/p)\,b(v)$ from each nonroot $v$. Then the oracle's answer to $(T,r,z)$ saturates every added arc:
--   $$
--   f_T(X)=\frac{U}{p}\,b(V\setminus\{r\}),
--   $$
--   where $X$ is the returned shore. That is, the conditioning test of Corollary 4.2 succeeds at budget $p$.
--
--   **Formalization Note.** $b(Y)$ is `mass b Y`, and rooted sides are `RootSide`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), proof of Corollary 4.2: 'ask the one-flow test whether the uncontracted graph is conditioned at rate U/p ... The test therefore succeeds as soon as p >= 2R, since f(X) >= lambda b(X)/R for all X.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Cor42

theorem budget_oracle_test_succeeds (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (r : ℕ) (hr : r ∈ G.vertices) (z : ℕ) (hz : z ∉ G.vertices) (b : ℕ → ℕ) (lam R U p : ℝ) (hlam : 0 < lam)
    -- lam lower-bounds every rooted cut, and R bounds the ratio lam b(X) / f(X)
    (hlow : ∀ X, RootSide G r X → lam ≤ cut G X)
    (hR : ∀ X, RootSide G r X → lam * (mass b X : ℝ) ≤ R * cut G X) (hR1 : 1 ≤ R)
    -- a scale with U ≤ 2 lam and a budget p ≥ 2R
    (hU : 0 ≤ U) (hUl : U ≤ 2 * lam) (hp : 2 * R ≤ p) :
    -- the conditioning test network at rate η = U / p
    let T : Network := ⟨insert z G.vertices, G.arcs ++ (G.vertices \ {r}).toList.map
        fun v => (⟨v, z, U / p * b v⟩ : Arc)⟩
    -- its single oracle call saturates all added arcs: the test of Corollary 4.2 succeeds
    cut T (O ⟨T, r, z⟩).shore = U / p * (mass b (G.vertices \ {r}) : ℝ) := by sorry

end ChenCapacityTerminals.Exact.Cor42
