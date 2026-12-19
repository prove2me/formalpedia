-- Prove2me | Theorems.hex_89.hex_24.Thm_AutobidInapprox_lemma_3_6_signal
-- name    : AutobidInapprox.lemma_3_6_signal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:59:55.786555+00:00
-- url     : https://prove2.me/theorems/89241253-67c4-5226-82d6-61639d3b2c55
-- title:
--   Lemma 3.6 under approximate signals (with strict own-item signals)
-- statement:
--   This is the extension of Lemma 3.6 to reserve prices set to approximate signals, which Section C (p. 37) asserts to be "essentially the same", with the hypothesis needed to make it true.
--
--   Consider the valuation profile (5) of the label assignment gadget with label set $L$, scale $\eta>0$, multiplier cap $M\ge1$ and $K>0$:
--
--   $$
--   v_{\sigma,\sigma}=\eta M,\qquad v_{\sigma,\sigma'}=\eta\ (\sigma\ne\sigma'),\qquad v_{\sigma,\perp}=\eta K .
--   $$
--
--   Each autobidder $\sigma$ faces reserve price $\mathrm{sig}_{\sigma j}$ on item $j$. The signals are $\gamma$-approximate for some $\gamma\ge0$ (Definition 3.16), that is, $\mathrm{sig}_{\sigma j}\in[\gamma v_{\sigma j},v_{\sigma j}]$. In addition, each autobidder's signal for its own label item is strict:
--
--   $$
--   \mathrm{sig}_{\sigma\sigma}<\eta M\qquad\text{for every }\sigma\in L .
--   $$
--
--   Then:
--
--   1. **Completeness.** For every label $\sigma$, the multipliers $m_\sigma=M$ and $m_{\sigma'}=1$ for $\sigma'\ne\sigma$ are part of an autobidding equilibrium.
--   2. **Soundness.** Every autobidding equilibrium satisfies one of the following two alternatives:
--      - every multiplier is at most $\dfrac{M|L|+K}{|L|+K}$; or
--      - some multiplier equals $M$, and every other multiplier is at most $1+\dfrac{M+|L|}{K}$.
--
--   The strictness hypothesis cannot be dropped. With $\mathrm{sig}=v$, which Definition 3.16 allows, the two-label gadget has equilibria violating both alternatives (lemma_3_6_signal_tie).
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Section C (p. 37: 'Lemma 3.6 is essentially the same'), Lemma 3.6 and valuation profile (5) (pp. 12-13, proof p. 26), Definition 3.16 (p. 17)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Lemma 3.6 under approximate signals, corrected** (arXiv:2602.09110v1, Section C, p. 37: "Lemma 3.6
is essentially the same" under reserve prices set to γ-approximate signals per Definition 3.16; the
corrected hypothesis is that each autobidder's signal for its own label item is strictly below its
value, without which the claim fails). Take the valuation profile (5) with scale `η > 0`, `M ≥ 1` and
`K > 0`, with reserve prices set to signals `sig` that are γ-approximate (`γ ≥ 0`) and satisfy
`sig_{σσ} < v_{σσ} = ηM` for every label `σ`. Then
* for every label `σ`, the multipliers `m_σ = M`, `m_{σ'} = 1` (`σ' ≠ σ`) are part of an
  autobidding equilibrium;
* every autobidding equilibrium satisfies one of: the maximum multiplier is at most
  `(M|L| + K)/(|L| + K)`; or the maximum multiplier is `M` and every other multiplier is at most
  `1 + (M + |L|)/K`. -/
theorem lemma_3_6_signal {L : Type} [Fintype L] (η M K γ : ℝ) (hη : 0 < η) (hM : 1 ≤ M)
    (hK : 0 < K) (hγ0 : 0 ≤ γ) (sig : L → Option L → ℝ) :
    let I : Instance L (Option L) := { labelGadget L η M K with signal := sig }
    I.GammaSignals γ → (∀ σ, sig σ (some σ) < η * M) →
    (∀ σ : L, ∃ x : L → Option L → ℝ, I.IsEquilibrium (fun σ' => if σ' = σ then M else 1) x) ∧
    ∀ (m : L → ℝ) (x : L → Option L → ℝ), I.IsEquilibrium m x →
      (∀ σ, m σ ≤ (M * Fintype.card L + K) / (Fintype.card L + K)) ∨
      (∃ σ, m σ = M ∧ ∀ σ', σ' ≠ σ → m σ' ≤ 1 + (M + Fintype.card L) / K) := by
  sorry

end AutobidInapprox
