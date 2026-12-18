-- Prove2me | Theorems.hex_8d.hex_9e.Thm_AutobidInapprox_theorem_3_17
-- name    : AutobidInapprox.theorem_3_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:46.758547+00:00
-- url     : https://prove2.me/theorems/8d9e7d64-a154-52a5-909e-d817f7d04b31
-- title:
--   Theorem 3.17 — revenue inapproximability under γ-approximate signals
-- statement:
--   Let $\gamma\in[0,1)$. For every constant $\varepsilon>0$ there is $s>0$ such that it is NP-hard to distinguish instances carrying $\gamma$-approximate signals, used as reserve prices, that have an autobidding equilibrium with revenue at least $\max\big(1,\frac1{\gamma+\varepsilon}\big)s$ from those all of whose autobidding equilibria have revenue below $s$. Hence computing an autobidding equilibrium whose revenue approximates the optimal one within $1/(\gamma+\varepsilon)$ is NP-hard.
--
--   Differences from the source:
--   - encoding: "it is NP-hard to compute an autobidding equilibrium that approximates the optimal one within a factor ρ" → EqApproxHard: there is s > 0 such that the promise problem (some equilibrium has objective ≥ max(1, ρ)·s) vs (every equilibrium has objective < s) is NP-hard under Karp reductions (published CookPvsNP); reason: the paper's reductions prove exactly this gap (completeness via (8)/Lemma 3.13, soundness via (7)/(9)); an algorithm returning an equilibrium with objective ≥ OPT/ρ decides it
--   - encoding: "under reserve prices set to γ-approximate signals" → the instance carries signals sig with γ·v ≤ sig ≤ v (Code.ValidSig γ); sig_ij is autobidder i's reserve price on item j: i can win j only if its bid is at least sig_ij and then pays max(sig_ij, highest competing bid); no item reserve prices; reason: the signals are part of the auctioneer's input (Definition 3.16); the paper's reductions choose them
--   - reading: approximation factor ρ (ρ ≥ 1 in (3), p. 9) → factor max(1, ρ); a factor ≤ 1 asks for the optimum itself; reason: an approximation factor below 1 is not meaningful; hardness at factor 1 follows from any larger gap
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Theorem 3.17, p. 17 (PDF 19); proof pp. 30-31 (PDF 32-33)

import Mathlib
import Definitions.hex_63.hex_4f.Def_AutobidInapprox_Problems

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Theorem 3.17** (arXiv:2602.09110v1, p. 17). Let `γ ∈ [0, 1)`. Under reserve prices set to
`γ`-approximate signals, for every constant `ε > 0` it is NP-hard to compute an autobidding
equilibrium whose revenue approximates the revenue-optimal one within a factor `1/(γ + ε)`: the gap
problem with factor `max(1, 1/(γ + ε))` on instances carrying `γ`-approximate signals is NP-hard. -/
theorem theorem_3_17 (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ε : ℝ) (hε : 0 < ε) :
    EqApproxHard (Code.ValidSig γ) .revenue (fun _ => 1 / (γ + ε)) := by sorry

end AutobidInapprox
