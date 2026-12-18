-- Prove2me | Theorems.hex_c1.hex_9d.Thm_AutobidInapprox_theorem_3_10
-- name    : AutobidInapprox.theorem_3_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:45.332059+00:00
-- url     : https://prove2.me/theorems/c19d6288-bcf3-56fb-a2b5-486e3131c4e4
-- title:
--   Theorem 3.10 — constant-factor inapproximability of the revenue-optimal equilibrium
-- statement:
--   For every constant $\rho\ge1$ there is $s>0$ such that it is NP-hard to distinguish plain autobidding instances (rational data, at least one autobidder) having an autobidding equilibrium with revenue at least $\rho s$ from those all of whose autobidding equilibria have revenue below $s$. Hence computing an autobidding equilibrium whose revenue is within a factor $\rho$ of the best equilibrium revenue is NP-hard.
--
--   Differences from the source:
--   - encoding: "it is NP-hard to compute an autobidding equilibrium that approximates the optimal one within a factor ρ" → EqApproxHard: there is s > 0 such that the promise problem (some equilibrium has objective ≥ max(1, ρ)·s) vs (every equilibrium has objective < s) is NP-hard under Karp reductions (published CookPvsNP); reason: the paper's reductions prove exactly this gap (completeness via (8)/Lemma 3.13, soundness via (7)/(9)); an algorithm returning an equilibrium with objective ≥ OPT/ρ decides it
--   - encoding: an autobidding instance (N = [n], S = [k], values v_ij, bound M) given to an algorithm → Code: n ≥ 1, k, rational M ≥ 1, nonnegative rational values, written in self-delimiting binary; no reserve prices; reason: NP-hardness needs a finite encoding; the reduction outputs rational data
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Theorem 3.10, p. 15 (PDF 17); proof pp. 28-29 (PDF 30-31)

import Mathlib
import Definitions.hex_63.hex_4f.Def_AutobidInapprox_Problems

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Theorem 3.10** (arXiv:2602.09110v1, p. 15). For every constant `ρ ≥ 1`, computing an autobidding
equilibrium whose revenue approximates the revenue-optimal autobidding equilibrium within a factor
`ρ` is NP-hard: there is a threshold `s > 0` such that it is NP-hard to distinguish plain instances
having an autobidding equilibrium with revenue at least `ρ·s` from plain instances all of whose
autobidding equilibria have revenue below `s`. -/
theorem theorem_3_10 (ρ : ℝ) (hρ : 1 ≤ ρ) :
    EqApproxHard Code.Valid .revenue (fun _ => ρ) := by sorry

end AutobidInapprox
