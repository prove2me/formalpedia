-- Prove2me | Theorems.hex_7c.hex_bf.Thm_InterdepComplexity_lemma_4_3
-- name    : InterdepComplexity.lemma_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:20:46.06649+00:00
-- url     : https://prove2.me/theorems/7cbffedd-d504-5a56-bcdf-17e39cc0d9be
-- title:
--   Lemma 4.3 (corrected: first clause $x_1(s)\vee\dots\vee x_n(s)$): deterministic $\gamma$-approximation iff satisfiability of a CNF
-- statement:
--   Given positive ratios $\rho$, signal orderings $\sigma$ and $\gamma\ge1$: there is $x\in TD(\sigma)$ with $R(\rho,x)\le\gamma$ if and only if some truth assignment of the variables $x_i(s)$ satisfies the clauses $x_1(s)\vee\dots\vee x_n(s)$ (all $s$), $\neg x_i(s)\vee\neg x_j(s)$ (all $s$, $i\ne j$), $\neg x_i(s_i,s_{-i})\vee x_i(s_i',s_{-i})$ (all $i$, $s_{-i}$, $(s_i,s_i')\in\sigma_i(s_{-i})$) and $\neg x_i(s)$ (all $s,i$ with $\rho_i(s)<1/\gamma$).
--
--   Differences from the source:
--   - correction: first clause family $x_i(s)\vee\cdots\vee x_n(s)$ → $x_1(s)\vee\cdots\vee x_n(s)$; reason: typo: the proof (p. 15) says the first two families are the probability constraint (1); with the printed clause (index $i$ unbound, or only agents $i..n$) the formula would not force one selected agent per profile
--   - generalization: parameters $(\rho,\sigma)$ of a value or cost setting → any positive $\rho$ and any relations $\sigma$; reason: the equivalence uses neither the form of $\rho$ nor of $\sigma$
--   - encoding: satisfiability of a CNF formula → existence of an assignment $a$ with `DetSatFormula ρ σ γ a` (one conjunct per clause family); reason: the clauses are stated literally as conditions on the assignment
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Lemma 4.3, p. 15 (PDF 16)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_d7.hex_38.Def_InterdepComplexity_Reformulations

namespace InterdepComplexity

/-- **Lemma 4.3** (corrected: first clause `x_1(s) ∨ ⋯ ∨ x_n(s)`) (Loiseau, Mauras and Xu,
Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Lemma 4.3, p. 15 (PDF 16)).
Given parameters `(ρ, σ)` and `γ ≥ 1`, there is a mechanism `x ∈ TD(σ)` with `R(ρ, x) ≤ γ` if
and only if the formula with clauses `x_1(s) ∨ ⋯ ∨ x_n(s)` (all `s`), `¬x_i(s) ∨ ¬x_j(s)`
(all `s`, `i ≠ j`), `¬x_i(s_i, s_{-i}) ∨ x_i(s'_i, s_{-i})` (all `i`, `s_{-i}`,
`(s_i, s'_i) ∈ σ_i(s_{-i})`) and `¬x_i(s)` (all `s`, `i` with `ρ_i(s) < 1/γ`) is satisfiable.

**Formalization Note.** The formula is `DetSatFormula ρ σ γ`, a predicate on truth assignments
`a : Fin n → Profile n k → Bool` with one conjunct per clause family. Stated for every table of
positive ratios and every collection of relations `σ` (the paper's parameters are a special
case). -/
theorem lemma_4_3 {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (hρ : ∀ i s, 0 < ρ i s)
    (σ : SignalOrders n k) (γ : ℝ) (hγ : 1 ≤ γ) :
    (∃ x ∈ detTruthful σ, ratioD ρ x ≤ γ) ↔
      ∃ a : Fin n → Profile n k → Bool, DetSatFormula ρ σ γ a := by sorry

end InterdepComplexity
