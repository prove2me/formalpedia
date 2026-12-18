-- Prove2me | Theorems.hex_70.hex_a5.Thm_InterdepComplexity_theorem_5
-- name    : InterdepComplexity.theorem_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:25:29.541633+00:00
-- url     : https://prove2.me/theorems/70a56e80-fed9-52a3-a5d8-54f5afaef828
-- title:
--   Theorem 5: $\Omega(k^n)$ oracle queries are needed to answer some $\mathrm{Val}_1$, $\mathrm{Cst}_1$ and $\mathrm{Det}_\gamma$ ($\gamma\ge1$) queries (corrected: optimal ratios are minima)
-- statement:
--   For every $n\ge2$ there is $\kappa>0$ such that for every $k\ge2$ there is a profile $\bar s$ with: every deterministic query algorithm (decision tree with free computation) that answers correctly at $\bar s$ on all non-decreasing positive rational value tables with $R^*_D\le1$ makes at least $\kappa k^n$ value queries on one of them — for $\mathrm{Det}_\gamma$ with every $\gamma\ge1$ (an agent selected at $\bar s$ by some $x\in TD(\sigma)$ with $R\le\gamma$) and for $\mathrm{Val}_1$ (the vector $x(\bar s)$ of some $x\in T(\sigma)$ with $R_V\le1$); and likewise with non-increasing cost tables and cost queries for $\mathrm{Det}_\gamma$ (every $\gamma\ge1$) and $\mathrm{Cst}_1$.
--
--   Differences from the source:
--   - reading: "some $\mathrm{Val}_\gamma$, $\mathrm{Cst}_\gamma$ and $\mathrm{Det}_\gamma$ queries" → $\mathrm{Det}_\gamma$ for every $\gamma\ge1$, $\mathrm{Val}_\gamma$ and $\mathrm{Cst}_\gamma$ with $\gamma=1$; reason: the proof establishes $\gamma=1$ (p. 30: "some $\mathrm{Val}_1$, $\mathrm{Cst}_1$ queries"; Corollary 5.6 states $\mathrm{Val}_1$, $\mathrm{Cst}_1$, $\mathrm{Det}_1$); for $\mathrm{Det}_\gamma$ the proof's instances with $\varepsilon<1/\gamma$ force the same answers, so every $\gamma\ge1$ is stated; $\mathrm{Val}_\gamma$ for every $\gamma$ would be false ($\gamma\ge n$: the uniform rule $x_i=1/n$ has $R_V\le n$ and needs no query)
--   - reading: "for all fixed $n\ge2$ and $k\ge2$ … $\Omega(k^n)$" → $\forall n\ge2\ \exists\kappa>0\ \forall k\ge2\ \exists\bar s$, bound $\kappa k^n$; reason: asymptotics in $k$ with $n$ fixed; the constant depends on $n$ only
--   - reading: query complexity (p. 8) → deterministic adaptive decision trees (`QueryTree`), arbitrary computation on answers, cost = number of queries; four clauses ($\mathrm{Det}_\gamma$, every $\gamma\ge1$, with value and with cost oracle, $\mathrm{Val}_1$ with value oracle, $\mathrm{Cst}_1$ with cost oracle); reason: the algebraic decision trees of [Ben83] are a special case, so the lower bound is at least as strong
--   - generalization: algorithms answering the query problem (all profiles, all instances with the promise) → algorithms only required to answer correctly at $\bar s$ on monotone instances with $R^*_D\le1$; reason: every algorithm for the query problem is such an algorithm ($R^*_D\le1$ implies $R^*_V,R^*_C\le1$), so the bound applies to it
--   - correction: $R^*_V,R^*_C,R^*_D$ defined with $\max_{x}$ (displays on p. 7) → $\min$ over $T(\sigma)$ / $TD(\sigma)$ (`optV`, `optC`, `optD`, infimum, attained); reason: typo: p. 2 calls them the *smallest (i.e., optimal)* ratios and Table 2 (p. 8) defines Val/Cst/Det as *minimizing*; with max the ratio $R^*_D$ of Theorems 4–5 would be unbounded and meaningless
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
--   - encoding: value and cost functions into $\mathbb R_{>0}$; answers $x(\bar s)\in\mathbb R^n$ → positive rational tables (`Fin n → Profile n k → ℚ`), the oracle answers rationals, and a $\mathrm{Val}_1$/$\mathrm{Cst}_1$ answer is a rational vector; reason: the lower bound is over a smaller family (the hard instances of the proof are rational), so it is not weaker; arithmetic on rational oracle answers yields rationals, and the answers the proof forces ($x(\bar s)$ the first or second unit vector) are rational
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Theorem 5, p. 2 (PDF 3)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_2b.hex_84.Def_InterdepComplexity_SignalClasses
import Definitions.hex_ae.hex_f5.Def_InterdepComplexity_QueryTrees

namespace InterdepComplexity

/-- **Theorem 5** (Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence,
arXiv:2603.18668v1, Theorem 5, p. 2 (PDF 3); restated p. 29, proved pp. 29–30). For all fixed
`n ≥ 2` and `k ≥ 2`, it requires at least `Ω(k^n)` queries to the input oracle (value or cost)
to answer some `Val_γ`, `Cst_γ` and `Det_γ` queries.

`Det_γ` for every `γ ≥ 1`; `Val_γ`, `Cst_γ` read with `γ = 1` (the proof's "some `Val_1`, `Cst_1`
queries", p. 30; for `γ ≥ n` the uniform rule answers `Val_γ` with no query): for every
`n ≥ 2` there is `κ > 0` such that for every `k ≥ 2` there is a profile `s̄` at which every query
algorithm answering correctly on all monotone instances with a deterministic rule of ratio `1`
makes at least `κ·k^n` queries on one of them. Four clauses: `Det_γ` (every `γ ≥ 1`) with a value
oracle, `Det_γ` (every `γ ≥ 1`) with a cost oracle, `Val_1` with a value oracle, `Cst_1` with a
cost oracle. (For `Det_γ` the proof's instances, with `ε < 1/γ`, give the same forcing.)

**Formalization Note.** Query algorithms are deterministic adaptive decision trees with free
computation (`QueryTree`, `NeedsQueries`: for every tree correct on the family there is a hard
instance in the family). The constant `κ` depends on `n` only and is fixed before `k`. The
family (non-decreasing values / non-increasing costs, `R*_D ≤ 1`) is the proof's; an algorithm
for the query problem must in particular be correct on it, and `R*_D ≤ 1` implies the promises
`R*_V ≤ 1`, `R*_C ≤ 1` (Corollary 2.5). -/
theorem theorem_5 :
    ∀ n : ℕ, 2 ≤ n → ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℕ, 2 ≤ k → ∃ sbar : Profile n k,
      (∀ γ : ℝ, 1 ≤ γ → NeedsQueries (valueFamily IsNondecreasing)
        (fun v i => DetAnswerOK (valueRatios (toReal v)) (valueOrders (toReal v)) γ sbar i)
        (κ * (k : ℝ) ^ n)) ∧
      (∀ γ : ℝ, 1 ≤ γ → NeedsQueries (costFamily IsNonincreasing)
        (fun c i => DetAnswerOK (costRatios (toReal c)) (costOrders (toReal c)) γ sbar i)
        (κ * (k : ℝ) ^ n)) ∧
      NeedsQueries (valueFamily IsNondecreasing)
        (fun v p => ValAnswerOK (valueRatios (toReal v)) (valueOrders (toReal v)) 1 sbar p)
        (κ * (k : ℝ) ^ n) ∧
      NeedsQueries (costFamily IsNonincreasing)
        (fun c p => CstAnswerOK (costRatios (toReal c)) (costOrders (toReal c)) 1 sbar p)
        (κ * (k : ℝ) ^ n) := by sorry

end InterdepComplexity
