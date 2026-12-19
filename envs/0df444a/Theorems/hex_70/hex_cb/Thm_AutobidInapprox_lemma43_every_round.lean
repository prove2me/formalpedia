-- Prove2me | Theorems.hex_70.hex_cb.Thm_AutobidInapprox_lemma43_every_round
-- name    : AutobidInapprox.lemma43_every_round
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:47:30.250094+00:00
-- url     : https://prove2.me/theorems/70cb1bc4-091a-5d50-88cc-e6da11dac615
-- title:
--   Soundness of the label gadget in every round when $K$ grows with $T$: $\bar m^{(t)}\le 1+2TM|\Sigma|/K$
-- statement:
--   This formalizes the remark following Corollary 4.4: if $K$ may grow with the number of rounds $T$, the time-average RoS constraints control the second highest multiplier in **every** round, not just in most rounds.
--
--   Let $\Sigma$ be a finite set of labels, and let $\eta>0$, $M\ge1$, $K>0$. Consider the label assignment gadget (5): one autobidder per label, items $1,\dots,|\Sigma|+1$, and valuations
--
--   $$
--   \frac1\eta v_{\sigma j}=\begin{cases} M & j=\sigma,\\ 1 & j\neq\sigma,\ j\le|\Sigma|,\\ K & j=|\Sigma|+1.\end{cases}
--   $$
--
--   Let $(m^{(1)},x^{(1)}),\dots,(m^{(T)},x^{(T)})$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1), with $\beta\le\eta M$. Write $\bar m^{(t)}$ for the second highest multiplier in round $t$. Then for every round $t\in[T]$,
--
--   $$
--   \bar m^{(t)}\le 1+\frac{2TM|\Sigma|}{K}.
--   $$
--
--   In particular, choosing $K\ge 2TM|\Sigma|/\epsilon$ guarantees $\bar m^{(t)}\le1+\epsilon$ in all rounds: the label assignment gadget is sound in every round, not only on the large set $T_{\mathrm{sound}}$ of [Lemma 4.3](p2m:theorem/ef8b9815-6f21-53e7-a8bb-650677045c3c). The paper does not use this route because a $K$ that depends on $T$ is restrictive.
--
--   **Formalization Note** The second highest multiplier is `secondHighest`. It is defined as $0$ when $|\Sigma|\le1$, in which case the bound holds trivially.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, p. 20, remark after Corollary 4.4 ('if K can be set large enough as a function of T, satisfying the average RoS constraint implies a bound on the second highest multiplier for all rounds'); setting of Lemma 4.3 and inequality (15), Section A.3, p. 32

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Soundness in every round when `K` grows with `T`** (arXiv:2602.09110v1, p. 20, the remark
after Corollary 4.4: "if `K` can be set large enough as a function of `T`, satisfying the average
RoS constraint implies a bound on the second highest multiplier for all rounds"). In the setting of
Lemma 4.3 — a second-price sequence satisfying the `β`-approximate time-average RoS constraints
(Definition 4.1) of the label assignment gadget (5) with `η > 0`, `M ≥ 1`, `K > 0`, `β ≤ ηM` — the
second highest multiplier satisfies `m̄^{(t)} ≤ 1 + 2TM|L|/K` in **every** round `t ∈ [T]`. -/
theorem lemma43_every_round {L : Type} [Fintype L] (η M K : ℝ) (hη : 0 < η) (hM : 1 ≤ M)
    (hK : 0 < K) (T : ℕ) (β : ℝ) (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ)
    (hseq : (labelGadget L η M K).IsSecondPriceSeq T β m x) (hβ : β ≤ η * M) :
    ∀ t ∈ Finset.Icc 1 T, secondHighest (m t) ≤ 1 + 2 * T * M * Fintype.card L / K := by sorry

end AutobidInapprox
