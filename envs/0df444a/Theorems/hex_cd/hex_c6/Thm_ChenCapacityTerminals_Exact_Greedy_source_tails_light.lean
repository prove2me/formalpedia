-- Prove2me | Theorems.hex_cd.hex_c6.Thm_ChenCapacityTerminals_Exact_Greedy_source_tails_light
-- name    : ChenCapacityTerminals.Exact.Greedy.source_tails_light
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:42:41.412644+00:00
-- url     : https://prove2.me/theorems/cdc673f5-ed2c-5a40-85bc-f8f59b3fec9b
-- title:
--   Lemma 2.2: tails of a source part are $\tau$-light, so a source with $f(C)\ge L$ has a full group
-- statement:
--   These are two facts from the proof of Lemma 2.2, about an unchanged final source $C$.
--
--   In the last round, the quotient digraph has an edge $A\to C$ when some original vertex $u\in A$ sends $w(u,C)>\tau$ into $C$. Let $C$ be a source of its condensation, so no other part has an edge into $C$. Then:
--
--   1. every external tail $u$ (one whose part is not $C$) sends at most $\tau$ into $C$: $w(u,C)\le\tau$;
--   2. if the external tails $T$ of $C$ carry total weight at least $L>0$ (as $f(C)\ge\lambda\ge L$), and $\tau=L/(4d)$ with $d\ge1$, then $|T|\ge 4d$. In particular the nonincreasing list of tails, split into consecutive groups of $d$, has at least one full group.
--
--   In the paper: "For a fixed unchanged source $C$, each external tail has mass at most $\tau$, since otherwise the pre-condensation graph would have had an incoming arc to its SCC, which consists of the one pre-round part $C$." and "In particular there must be at least one full group when $C$ exists and $L\le\lambda$."
--
--   **Formalization Note.** `part u` is the current part containing $u$, and the source property is the hypothesis `hsource`. The tails are listed without multiplicity, so the count of full groups is $\lfloor|T|/d\rfloor$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.2, proof of Lemma 2.2: 'each external tail has mass at most τ, since otherwise the pre-condensation graph would have had an incoming arc to its SCC' and 'In particular there must be at least one full group when C exists and L ≤ λ.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Greedy

open Finset in
theorem source_tails_light {V : Type} [DecidableEq V] (C : Finset V) (part : V → Finset V)
    (w : V → Finset V → ℝ) (τ : ℝ)
    -- C is a source of the condensation: no part A ≠ C has a quotient edge A → C,
    -- where A → C means some u ∈ A sends more than τ into C
    (hsource : ∀ u : V, part u ≠ C → ¬ τ < w u C) :
    -- every external tail (a vertex outside C, whose part differs from C) sends at most τ into C
    (∀ u : V, part u ≠ C → w u C ≤ τ) ∧
    -- if the external tails T carry total weight f(C) ≥ L > 0 with τ = L/(4d), there are
    -- at least 4d tails, so the sorted list has at least one full group of d tails
    (∀ (T : Finset V) (L : ℝ) (d : ℕ), 1 ≤ d → 0 < L → τ = L / (4 * d) →
      (∀ u ∈ T, part u ≠ C) → L ≤ T.sum (fun u => w u C) →
      4 * d ≤ T.card ∧ 1 ≤ T.card / d) := by sorry

end ChenCapacityTerminals.Exact.Greedy
