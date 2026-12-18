-- Prove2me | Theorems.hex_ca.hex_9b.Thm_AutobidInapprox_lemma_3_13
-- name    : AutobidInapprox.lemma_3_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:52:24.170873+00:00
-- url     : https://prove2.me/theorems/ca9b7af4-eaef-543d-ab76-f9794464e9dc
-- title:
--   Lemma 3.13 — the incumbent edge item (corrected first clause: M ≥ 2(1+ε))
-- statement:
--   Let $\varepsilon>0$ and let $I$ be an instance without signals (nonnegative data) that contains an edge gadget (Tables 4 and 5). In every equilibrium: if $M\ge2(1+\varepsilon)$ and $m_{e,\sigma}=M$ for some $\sigma$, the incumbent wins at least a $1-2\varepsilon$ fraction of the incumbent item; independently of that bound on $M$, if every $m_{e,\sigma}\le1+\varepsilon$, the edge autobidder wins the whole incumbent item.
--
--   Differences from the source:
--   - correction: no bound on M is stated in the first clause → the first implication also assumes 2(1 + ε) ≤ M; reason: the displayed counterexample at M = 2, ε = 0.1 refutes only the first clause. The second clause is retained for every valid M. Excluded cases: the first-clause conclusion when M < 2(1+ε)
--   - generalization: an edge e of the instance built by the reduction → an edge gadget inside any instance without signals (other gadgets may carry item reserve prices); reason: the proof only uses the values on the two edge items; the reduction's instance is a special case
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Lemma 3.13, p. 16 (PDF 18); Tables 4-5; proof pp. 29-30 (PDF 31-32)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Lemma 3.13** (arXiv:2602.09110v1, pp. 16, 29-30; corrected first clause:
`M ≥ 2(1 + ε)`). Fix an edge with
autobidders `c σ` (multipliers `m_{e,σ}`), edge autobidder and incumbent edge autobidder as in
Tables 4 and 5, inside an instance without signals. In every autobidding equilibrium: if
`M ≥ 2(1+ε)` and `m_{e,σ} = M` for some `σ`, the incumbent edge autobidder wins at least a `1 − 2ε` fraction of the
incumbent edge item; if `m_{e,σ} ≤ 1 + ε` for all `σ`, the edge autobidder wins the whole incumbent
edge item. -/
theorem lemma_3_13 (ε : ℝ) (hε : 0 < ε) {N S L : Type} [Fintype N] [Fintype S]
    (I : Instance N S) (hI : I.Valid) (hsig : ∀ i j, I.signal i j = 0)
    (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    (2 * (1 + ε) ≤ I.M → (∃ σ, m (c σ) = I.M) → 1 - 2 * ε ≤ x incB incItem) ∧
    ((∀ σ, m (c σ) ≤ 1 + ε) → x edgeB incItem = 1) := by sorry

end AutobidInapprox
