-- Prove2me | Theorems.hex_a3.hex_26.Thm_MetricTSPSublinear_claim_9_4
-- name    : MetricTSPSublinear.claim_9_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:51:59.586235+00:00
-- url     : https://prove2.me/theorems/a3260171-7f8b-4ada-8bb0-399154df24c3
-- title:
--   Claim 9.4: membership in $F_{\mathrm{split}}$ and fragments as subtrees
-- statement:
--   The structural facts behind **Claim 9.4** of Azarmehr–Behnezhad (recovering the fragment of a vertex).
--
--   **Setting.** Let $F_{\mathrm{root}}$ be a rooted forest on the vertex set $V=\{1,\dots,n\}$, given by a parent map $\mathrm{par}$ with root set $R$ ($\mathrm{par}(r)=r$ for $r\in R$) and a rank function that strictly decreases along $\mathrm{par}$ outside $R$. For a vertex $v$:
--
--   1. the *subtree* $\mathrm{sub}(v)$ is the set of vertices having $v$ as an ancestor-or-self;
--   2. for a sample $S\subseteq V$, $F_{\mathrm{split}}=R\cup\{v:\ v\text{ is an ancestor-or-self of some }x\in S\}$;
--   3. the *fragment* of $u\notin F_{\mathrm{split}}$ is its class under the equivalence closure of the parent relation among vertices outside $F_{\mathrm{split}}$;
--   4. the *top* of $u$ is $\mathrm{par}^m(u)$ for the least $m$ with $\mathrm{par}^{m+1}(u)\in F_{\mathrm{split}}$.
--
--   **Claim.**
--
--   1. *Membership test:* $v\in F_{\mathrm{split}}$ if and only if $v\in R$ or $\mathrm{sub}(v)\cap S\neq\emptyset$.
--   2. *Fragment recovery:* for $u\notin F_{\mathrm{split}}$, the top $x$ of $u$ is an ancestor-or-self of $u$ with $x\notin F_{\mathrm{split}}$ and $\mathrm{par}(x)\in F_{\mathrm{split}}$. It is the unique ancestor-or-self of $u$ with these two properties, and the fragment of $u$ is exactly $\mathrm{sub}(x)$.
--
--   In the paper's words: "$v\in F_{\mathrm{split}}$ if and only if $v\in S_{\mathrm{root}}$ or a vertex in the subtree of $v$ is in $S_{\mathrm{split}}$", and "the fragment of $v$ consists of the subtree of $x$", where $x$ is the vertex on the path from $v$ to its root whose parent is in $F_{\mathrm{split}}$. These two facts justify the DFS-based subroutine of Claim 9.4, which tests membership in $F_{\mathrm{split}}$ by exploring the subtree and then recovers the fragment as a subtree.
--
--   **Formalization Note** The definitions `MTSPFR.sub`, `MTSPFR.Fsplit`, `MTSPFR.frag`, `MTSPFR.top` and `MTSPFR.Anc` are those of the published definition module `MTSPR_MATH3`. The fragment is the vertex set only; the paper's fragment additionally contains the edge from $x$ to its parent.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.1, Claim 9.4 and its proof (p.36)

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

open scoped Classical

namespace MetricTSPSublinear

theorem claim_9_4 {n : ℕ} (par : Fin n → Fin n) (rank : Fin n → ℕ) (R S : Finset (Fin n))
    (hR : ∀ r ∈ R, par r = r) (hrank : ∀ v, v ∉ R → rank (par v) < rank v) :
    (∀ v, v ∈ MTSPFR.Fsplit par R S ↔ v ∈ R ∨ ∃ x ∈ S, x ∈ MTSPFR.sub par v) ∧
    (∀ u, u ∉ MTSPFR.Fsplit par R S →
      MTSPFR.Anc par u (MTSPFR.top par (MTSPFR.Fsplit par R S) u) ∧
      MTSPFR.top par (MTSPFR.Fsplit par R S) u ∉ MTSPFR.Fsplit par R S ∧
      par (MTSPFR.top par (MTSPFR.Fsplit par R S) u) ∈ MTSPFR.Fsplit par R S ∧
      (∀ x, MTSPFR.Anc par u x → x ∉ MTSPFR.Fsplit par R S → par x ∈ MTSPFR.Fsplit par R S →
        x = MTSPFR.top par (MTSPFR.Fsplit par R S) u) ∧
      MTSPFR.frag par (MTSPFR.Fsplit par R S) u =
        MTSPFR.sub par (MTSPFR.top par (MTSPFR.Fsplit par R S) u)) := by sorry

end MetricTSPSublinear
