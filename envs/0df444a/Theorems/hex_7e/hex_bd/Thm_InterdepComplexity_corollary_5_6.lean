-- Prove2me | Theorems.hex_7e.hex_bd.Thm_InterdepComplexity_corollary_5_6
-- name    : InterdepComplexity.corollary_5_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:24:48.234707+00:00
-- url     : https://prove2.me/theorems/7ebd27fd-e36a-54b4-8a34-3271eba18717
-- title:
--   Corollary 5.6: the $\Omega(k^n)$ query lower bound holds even for monotone SOS values (or costs) (corrected: optimal ratios are minima)
-- statement:
--   As Theorem 5 with the families restricted to SOS functions: for every $n\ge2$ there is $\kappa>0$ such that for every $k\ge2$ there is $\bar s$ at which every query algorithm answering correctly on all non-decreasing SOS value tables (resp. non-increasing SOS cost tables) with $R^*_D\le1$ makes at least $\kappa k^n$ queries on one of them, for $\mathrm{Det}_1$ (value and cost oracles), $\mathrm{Val}_1$ (values) and $\mathrm{Cst}_1$ (costs).
--
--   Differences from the source:
--   - reading: "for all fixed $n\ge2$ and $k\ge2$ … $\Omega(k^n)$" → $\forall n\ge2\ \exists\kappa>0\ \forall k\ge2\ \exists\bar s$, bound $\kappa k^n$; reason: as in Theorem 5
--   - reading: query complexity; "monotone SOS (value or cost)" → decision trees (`QueryTree`); four clauses with non-decreasing SOS values / non-increasing SOS costs; reason: as in Theorem 5; monotone as on p. 4
--   - generalization: algorithms answering the query problem → algorithms only required to answer correctly at $\bar s$ on the family with $R^*_D\le1$; reason: as in Theorem 5
--   - correction: $R^*_V,R^*_C,R^*_D$ defined with $\max_{x}$ (displays on p. 7) → $\min$ over $T(\sigma)$ / $TD(\sigma)$ (`optV`, `optC`, `optD`, infimum, attained); reason: typo: p. 2 calls them the *smallest (i.e., optimal)* ratios and Table 2 (p. 8) defines Val/Cst/Det as *minimizing*; with max the ratio $R^*_D$ of Theorems 4–5 would be unbounded and meaningless
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
--   - encoding: value and cost functions into $\mathbb R_{>0}$; answers $x(\bar s)\in\mathbb R^n$ → positive rational tables (`Fin n → Profile n k → ℚ`), the oracle answers rationals, and a $\mathrm{Val}_1$/$\mathrm{Cst}_1$ answer is a rational vector; reason: the lower bound is over a smaller family (the hard instances of the proof are rational), so it is not weaker; arithmetic on rational oracle answers yields rationals, and the answers the proof forces ($x(\bar s)$ the first or second unit vector) are rational
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Corollary 5.6, p. 30 (PDF 31)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_2b.hex_84.Def_InterdepComplexity_SignalClasses
import Definitions.hex_ae.hex_f5.Def_InterdepComplexity_QueryTrees

namespace InterdepComplexity

/-- **Corollary 5.6** (Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence,
arXiv:2603.18668v1, Corollary 5.6, p. 30 (PDF 31)). For all fixed `n ≥ 2` and `k ≥ 2`, it
requires at least `Ω(k^n)` queries to the input oracle (value or cost) to answer some `Val_1`,
`Cst_1` and `Det_1` queries, even with monotone SOS (value or cost) functions.

Same form as Theorem 5 with the families restricted to monotone SOS functions: for every `n ≥ 2`
there is `κ > 0` such that for every `k ≥ 2` there is a profile `s̄` at which every query
algorithm answering correctly on all monotone SOS instances with a deterministic rule of ratio
`1` makes at least `κ·k^n` queries on one of them; clauses `Det_1` (value oracle), `Det_1` (cost
oracle), `Val_1` (value oracle), `Cst_1` (cost oracle).

**Formalization Note.** As in Theorem 5 (`QueryTree`, `NeedsQueries`, `κ` fixed before `k`). -/
theorem corollary_5_6 :
    ∀ n : ℕ, 2 ≤ n → ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℕ, 2 ≤ k → ∃ sbar : Profile n k,
      NeedsQueries (valueFamily fun v => IsNondecreasing v ∧ IsSOSValues v)
        (fun v i => DetAnswerOK (valueRatios (toReal v)) (valueOrders (toReal v)) 1 sbar i)
        (κ * (k : ℝ) ^ n) ∧
      NeedsQueries (costFamily fun c => IsNonincreasing c ∧ IsSOSCosts c)
        (fun c i => DetAnswerOK (costRatios (toReal c)) (costOrders (toReal c)) 1 sbar i)
        (κ * (k : ℝ) ^ n) ∧
      NeedsQueries (valueFamily fun v => IsNondecreasing v ∧ IsSOSValues v)
        (fun v p => ValAnswerOK (valueRatios (toReal v)) (valueOrders (toReal v)) 1 sbar p)
        (κ * (k : ℝ) ^ n) ∧
      NeedsQueries (costFamily fun c => IsNonincreasing c ∧ IsSOSCosts c)
        (fun c p => CstAnswerOK (costRatios (toReal c)) (costOrders (toReal c)) 1 sbar p)
        (κ * (k : ℝ) ^ n) := by sorry

end InterdepComplexity
