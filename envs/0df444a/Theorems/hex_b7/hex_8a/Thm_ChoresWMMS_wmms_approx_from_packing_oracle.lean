-- Prove2me | Theorems.hex_b7.hex_8a.Thm_ChoresWMMS_wmms_approx_from_packing_oracle
-- name    : ChoresWMMS.wmms_approx_from_packing_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:06:59.17124+00:00
-- url     : https://prove2.me/theorems/b78ad704-6c8a-5123-a955-9639bf835def
-- title:
--   Relaxed packing oracle $\Rightarrow$ $\mathrm{WMMS}_i\le\mu\le(1+\epsilon)(1+\delta)\mathrm{WMMS}_i$ in $\lceil(n-1)/\delta\rceil+1$ calls
-- statement:
--   A relaxed bin-packing oracle yields a $(1+\epsilon)(1+\delta)$-approximation of $\mathrm{WMMS}_i$ with at most $\lceil (n-1)/\delta\rceil+1$ calls (the Hochbaum–Shmoys dual approximation, WMMS form).
--
--   Let $I$ be a valid instance with $n$ agents, $i$ an agent, $\delta>0$, $\epsilon\ge0$. Consider the guesses
--   $$
--   g_k=L(1+\delta)^k,\qquad L=\frac{w_i\,v_i(M)}{\sum_l w_l},\qquad t_k=\frac{g_k}{w_i}.
--   $$
--   Let $O(k)$ be an oracle that either fails or returns an allocation, with
--
--   1. (completeness) if the items can be packed for agent $i$ into bins of sizes $t_k w_1,\dots,t_k w_n$, then $O(k)$ does not fail;
--   2. (soundness) if $O(k)$ returns $B$, then $v_i(B_l)\le(1+\epsilon)\,t_k\,w_l$ for all $l$.
--
--   Then the least $k$ at which $O$ succeeds satisfies $k\le\lceil(n-1)/\delta\rceil$, and
--   $$
--   \mathrm{WMMS}_i\ \le\ (1+\epsilon)\,g_k\ \le\ (1+\epsilon)(1+\delta)\,\mathrm{WMMS}_i .
--   $$
--
--   This is the mathematical skeleton of the PTAS that Appendix A.2 uses to approximate $\mathrm{WMMS}_i$. The relaxed oracle is the Hochbaum–Shmoys $\epsilon$-dual approximation for bin packing with variable bin sizes (large jobs by dynamic programming, small jobs greedily). The proof combines [the bin-packing characterization](p2m:theorem/862bffe0-7d67-5958-b010-349549cb1fc9) with [the WMMS dual search](p2m:theorem/5239632b-0108-5ac7-a5fb-47eb1611e261).
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (p. 29): PTAS of [21] for WMMS_i; [21] Hochbaum & Shmoys, 'A polynomial approximation scheme for scheduling on uniform processors: using the dual approximation approach', SIAM J. Comput. 17(3):539-551, 1988.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_approx_from_packing_oracle {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (O : ℕ → Option (M → N))
    (hcomplete : ∀ k, (∃ B : M → N, ∀ l, I.cost i (bundle B l) ≤
        ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k / I.w i) * I.w l) → (O k).isSome)
    (hsound : ∀ k B, O k = some B → ∀ l, I.cost i (bundle B l) ≤
        (1 + ε) * ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k / I.w i) * I.w l) :
    ∃ k : ℕ, k ≤ ⌈((Fintype.card N : ℝ) - 1) / δ⌉₊ ∧ (O k).isSome ∧
      (∀ k' < k, (O k').isSome = false) ∧
      WMMS I i ≤ (1 + ε) * ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k) ∧
      (1 + ε) * ((I.w i * I.cost i univ / ∑ l, I.w l) * (1 + δ) ^ k) ≤
        (1 + ε) * (1 + δ) * WMMS I i := by sorry

end ChoresWMMS
