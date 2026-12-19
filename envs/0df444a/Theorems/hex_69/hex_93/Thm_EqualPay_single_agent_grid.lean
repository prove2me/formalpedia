-- Prove2me | Theorems.hex_69.hex_93.Thm_EqualPay_single_agent_grid
-- name    : EqualPay.single_agent_grid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:40:21.556082+00:00
-- url     : https://prove2.me/theorems/6993b9cf-a9bd-5361-b8d3-9e0e39fd731f
-- title:
--   Single-agent grid: zero-cost actions and grid contracts $1-W/((c_j+W)2^k)$ give half of every isolated best-response profit
-- statement:
--   This is the strongly polynomial grid of the single-agent FPTAS of Dütting–Ezra–Feldman–Kesselheim (Algorithm 4 with $\varepsilon=1/2$), applied to one agent $i$ acting alone.
--
--   Let $\langle A,\{T_i\},f,c\rangle$ be a valid instance and fix an agent $i$. Let
--   $$W=\max_{D\subseteq T_i}\big(f(D)-c(D)\big)\ \ge 0$$
--   be the best welfare of agent $i$ alone. Let $K$ satisfy $(2^{|T_i|}+1)\,|T_i|<2^K$. For each action $j\in T_i$ with $c_j>0$ and each $k\le K$, consider the grid contract
--   $$\alpha_{j,k}=1-\frac{W}{(c_j+W)\,2^k}.$$
--   Let $Y_{j,k}\subseteq T_i$ be any best response of agent $i$ alone to $\alpha_{j,k}$, i.e. a maximizer of $\alpha_{j,k} f(D)-c(D)$ over $D\subseteq T_i$. Suppose $L$ satisfies:
--   1. $f(A_0)\le L$, where $A_0$ is the set of all zero-cost actions;
--   2. $(1-\alpha_{j,k})f(Y_{j,k})\le L$ for all such $j,k$.
--
--   Then for every $\beta\in[0,1]$ and every best response $Y\subseteq T_i$ of agent $i$ alone to $\beta$,
--   $$(1-\beta)\,f(Y)\ \le\ 2L.$$
--
--   The number of grid contracts is polynomial in $|T_i|$, independent of the bit length of $f$. This is what makes the single-agent step strongly polynomial in the oracle model.
--
--   **Formalization Note** The proof uses an upper-envelope bound: some best-response pair has profit at least $W/(2^{|T_i|}+1)$ (cf. Observation 4.3 of the source). It also uses the monotonicity of the best response's reward in the share, so ties in the $Y_{j,k}$ are arbitrary.
-- source:
--   Duetting, Ezra, Feldman, Kesselheim, Multi-Agent Combinatorial Contracts, arXiv:2405.08260v1, Section 4.1, Algorithm 4, Lemma 4.4, Theorem 4.2 (with epsilon = 1/2) and Observation 4.3; used for Theorem 3.3 of Feldman, Gal-Tzur, Ponitka, Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, p. 12

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model

set_option autoImplicit false

namespace EqualPay

theorem single_agent_grid {n m : ℕ} (I : Instance n m) (hI : I.IsValid) (i : Fin n) (W : ℝ) (K : ℕ)
    (hW : ∀ D ⊆ I.actions i, I.f D - I.cost D ≤ W) (hW0 : 0 ≤ W)
    (hWD : ∃ D ⊆ I.actions i, I.f D - I.cost D = W)
    (hK : ((2 : ℝ) ^ (I.actions i).card + 1) * (I.actions i).card < 2 ^ K)
    (Yg : Fin m → ℕ → Finset (Fin m))
    (hYg : ∀ j ∈ I.actions i, 0 < I.c j → ∀ k ≤ K, Yg j k ⊆ I.actions i ∧
      ∀ D ⊆ I.actions i, (1 - W / ((I.c j + W) * 2 ^ k)) * I.f D - I.cost D ≤
        (1 - W / ((I.c j + W) * 2 ^ k)) * I.f (Yg j k) - I.cost (Yg j k))
    (L : ℝ) (hLZ : I.f (Finset.univ.filter fun j => I.c j = 0) ≤ L)
    (hL : ∀ j ∈ I.actions i, 0 < I.c j → ∀ k ≤ K, W / ((I.c j + W) * 2 ^ k) * I.f (Yg j k) ≤ L)
    (β : ℝ) (Y : Finset (Fin m)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hYA : Y ⊆ I.actions i)
    (hY : ∀ D ⊆ I.actions i, β * I.f D - I.cost D ≤ β * I.f Y - I.cost Y) :
    (1 - β) * I.f Y ≤ 2 * L := by sorry

end EqualPay
