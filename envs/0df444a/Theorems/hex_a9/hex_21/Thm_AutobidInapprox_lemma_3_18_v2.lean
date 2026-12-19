-- Prove2me | Theorems.hex_a9.hex_21.Thm_AutobidInapprox_lemma_3_18_v2
-- name    : AutobidInapprox.lemma_3_18_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:09:03.984276+00:00
-- url     : https://prove2.me/theorems/a9210b8d-13b7-5753-bdba-58febad46047
-- title:
--   Lemma 3.18 — the incumbent edge item under γ-approximate signals (corrected clause-specific boundary conditions; $M>1$ in the second clause)
-- statement:
--   Let $\gamma\in[0,1)$, $\varepsilon>0$, and let $I$ be an instance with $\gamma$-approximate signal reserves containing an edge gadget. In every equilibrium: (i) if $M\ge2(1+\varepsilon)$, the incumbent's signal on the incumbent item is strictly below its value, and some $m_{e,\sigma}=M$, the incumbent wins at least $1-2\varepsilon$ of that item; (ii) if $M>1$, the edge autobidder's signal on the edge item is the lower endpoint $\gamma v$ and all $m_{e,\sigma}\le1+\varepsilon$, the edge autobidder wins at least $1-\gamma$ of the incumbent item.
--
--   Differences from the source:
--   - correction: no bound on M is stated in the first clause → the first implication also assumes 2(1 + ε) ≤ M; reason: the Lemma 3.13 counterexample refutes only that clause, so the second clause remains independent of M. Excluded cases: the first-clause conclusion when M < 2(1+ε)
--   - correction: arbitrary γ-approximate signals → clause-specific signal guards: the first clause assumes the incumbent's signal on its item is strictly below its value, while the second assumes the edge autobidder's edge-item signal is γ times its value; reason: an incumbent signal equal to value permits the first counterexample by leaving the item partly unsold, while an edge signal equal to value removes the surplus needed for the second clause. These are the exact source-proof conditions; no signals on unrelated bidder-item pairs are fixed. Excluded cases: the respective counterexample boundary in each clause
--   - reading: "Otherwise" → if m_{e,σ} ≤ 1 + ε for all σ; reason: the case split of Lemma 3.13, which this lemma adapts; by (6) the multipliers m_{e,σ} lie in [1, 1+ε] ∪ {M}
--   - generalization: an edge e of the instance built by the reduction → an edge gadget inside any instance with γ-approximate signals; reason: the proof only uses the two edge items; the reduction's instance is a special case
--   - correction: no bound on $M$ in the second clause → the second clause assumes $M>1$; reason: at $M=1$ every multiplier equals $1$, so maximal pacing is void. With $\gamma=0$, $\varepsilon=1$, $M=1$, no labels, and the edge autobidder's signal on the incumbent item equal to its value $2$, the profile in which the edge autobidder wins the edge item and the incumbent item stays unsold is an equilibrium, and the edge autobidder wins $0<1-\gamma$ of the incumbent item. The source sets $M\gg1$ (p. 13). Excluded: the degenerate bound $M=1$
--
--   **Formalization Note.** This statement supersedes `AutobidInapprox.lemma_3_18`, whose second clause had no bound on $M$ and was disproved. It has not been machine-checked.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Lemma 3.18, p. 18 (PDF 20); proof p. 31 (PDF 33)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Lemma 3.18** (arXiv:2602.09110v1, pp. 18, 31; corrected boundary conditions on `M` and
the two signal reserves). Fix an edge as in Tables 4 and 5 inside an instance whose reserve prices
are `γ`-approximate signals, with `γ ∈ [0, 1)`. In every autobidding equilibrium: if
`M ≥ 2(1+ε)`, the incumbent's signal is strictly below its value, and `m_{e,σ} = M` for some `σ`, the
incumbent edge autobidder wins at least a `1 − 2ε` fraction of the incumbent edge item; otherwise,
i.e. if `m_{e,σ} ≤ 1 + ε` for all `σ`, and the edge autobidder's signal on the edge item is the
lower endpoint `γ·v`, the edge autobidder wins at least a `1 − γ` fraction of the incumbent item.

Corrected version: the second clause also assumes `M > 1`. At `M = 1` no autobidder can raise
its multiplier, and an edge autobidder whose signal on the incumbent item equals its value may leave
that item unsold. -/
theorem lemma_3_18_v2 (γ ε : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε) {N S L : Type}
    [Fintype N] [Fintype S] (I : Instance N S) (hI : I.Valid)
    (hsig : I.GammaSignals γ) (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    (2 * (1 + ε) ≤ I.M → I.signal incB incItem < I.val incB incItem →
      (∃ σ, m (c σ) = I.M) → 1 - 2 * ε ≤ x incB incItem) ∧
    (1 < I.M → I.signal edgeB edgeItem = γ * I.val edgeB edgeItem →
      (∀ σ, m (c σ) ≤ 1 + ε) → 1 - γ ≤ x edgeB incItem) := by sorry

end AutobidInapprox
