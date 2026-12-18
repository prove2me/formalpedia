-- Prove2me | Theorems.hex_86.hex_15.Thm_ExplainInfoDesign_theorem_3_2
-- name    : ExplainInfoDesign.theorem_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:34:33.337487+00:00
-- url     : https://prove2.me/theorems/86154b61-242a-5918-b02c-1560eb8f5590
-- title:
--   Theorem 3.2 — uniform prior: K′ ≥ 3K/2 interval-partitional signals keep 2/3 of OPT_I(K), and 2/3 is tight
-- statement:
--   **Theorem 3.2.** Let $\mathcal C_{\mathrm{unif}}$ be the class of instances $\mathcal I=(F,u)$ with $F=\mathrm{Uniform}[0,1]$ and any $u$.
--   * For any $\mathcal I\in\mathcal C_{\mathrm{unif}}$, $K\ge2$, $K'\ge3K/2$: $\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K')\ge\frac23\mathrm{OPT}_{\mathcal I}(K)$.
--   * There exists $\mathcal I\in\mathcal C_{\mathrm{unif}}$ such that, for $K\ge2$, $K'\ge3$: $\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K')\le\frac23\mathrm{OPT}_{\mathcal I}(K)$.
--
--   Therefore, for $K\ge2$, $K'\ge3K/2$, $\mathrm{PoE}(\mathcal C_{\mathrm{unif}},K,K')=\inf_{\mathcal I}\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K')/\mathrm{OPT}_{\mathcal I}(K)=\frac23$. The instance of the second part also has $\mathrm{OPT}_{\mathcal I}(K)>0$, so its ratio is defined.
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - encoding: PoE as the ratio OPT^·_I(K)/OPT_I(K) and its infimum over the class → a multiplicative bound for every instance of the class plus matching instances with OPT_I(K) > 0; reason: OPT_I(K) can be 0 (u = 0 at every attainable posterior mean); no division by zero
--   - encoding: OPT as a max → real supremum (iSup) over the policies of the class; reason: the values lie in [0, 1], the class is nonempty; attainment is Lemma 4.1 / Corollary 4.1
--   - encoding: K′ ≥ 3K/2 → 3K ≤ 2K′; reason: the same condition on natural numbers
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Theorem 3.2, p. 12 (PDF 13)

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Theorem 3.2** (arXiv:2508.14196v4, p. 12). Let `C_unif` be the class of instances
`I = (F, u)` with `F = Uniform[0, 1]` and any `u`.
* For every `I ∈ C_unif`, `K ≥ 2` and `K' ≥ 3K/2`: `OPT^part_I(K') ≥ (2/3) OPT_I(K)`.
* There is `I ∈ C_unif` such that for all `K ≥ 2`, `K' ≥ 3`: `OPT^part_I(K') ≤ (2/3) OPT_I(K)`.
Therefore `PoE(C_unif, K, K') = 2/3` for `K ≥ 2`, `K' ≥ 3K/2`.

**Formalization Note.** `K' ≥ 3K/2` is `3K ≤ 2K'`. The instance of the second part also has
`OPT_I(K) > 0`, so that its ratio is defined. -/
theorem theorem_3_2 :
    (∀ u : ℝ → ℝ, IsUtility stateInterval u → ∀ K K' : ℕ, 2 ≤ K → 3 * K ≤ 2 * K' →
        (2 / 3 : ℝ) * OPT unifUnit u K ≤ OPTpart unifUnit u K') ∧
    (∃ u : ℝ → ℝ, IsUtility stateInterval u ∧ ∀ K K' : ℕ, 2 ≤ K → 3 ≤ K' →
        0 < OPT unifUnit u K ∧ OPTpart unifUnit u K' ≤ (2 / 3 : ℝ) * OPT unifUnit u K) := by sorry

end ExplainInfoDesign
