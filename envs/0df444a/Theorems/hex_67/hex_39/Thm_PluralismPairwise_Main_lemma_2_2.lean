-- Prove2me | Theorems.hex_67.hex_39.Thm_PluralismPairwise_Main_lemma_2_2
-- name    : PluralismPairwise.Main.lemma_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:21.55849+00:00
-- url     : https://prove2.me/theorems/67393bc8-5072-589e-a5a6-2f6df74bedfa
-- title:
--   Lemma 2.2 — zero-threshold latent states and response distribution
-- statement:
--   At zero valence and decisiveness thresholds, the latent state is decisive: it is the forward state when $\kappa\ge0$ and the reverse state when $\kappa<0$, under the shared forward tie-break at $\kappa=0$. For every link function and $\beta>0$, the four response probabilities are $h(\beta\kappa)$, $h(-\beta\kappa)$, $0$, and $0$ for forward, reverse, indifference, and conflict.
--
--   Differences from the source:
--   - encoding: the source arbitrarily chooses either decisive state when $\kappa=0$ → Lean fixes the forward state; reason: a single convention makes the latent state a function and is reused in Definition C.5
-- source:
--   arXiv:2607.02672v2, Lemma 2.2, p. 12 (PDF 13)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Lemma 2.2, p. 12 (PDF 13). -/
theorem lemma_2_2 {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*} [∀ x, Fintype (Y x)]
    {I : Type*} [Fintype I] (h : LinkFunction) (beta : ℝ) (hbeta : 0 < beta)
    (phi : RuleAggregator (Rule X Y)) (M : PriorityModel I (Rule X Y))
    (hmodel : IsPriorityModel M) (hnorm : IsNormalized M) (q : Query X Y) :
    (latentState phi M 0 0 q = .prefer ↔ 0 ≤ decisiveness phi M q) ∧
    (latentState phi M 0 0 q = .reverse ↔ decisiveness phi M q < 0) ∧
    latentState phi M 0 0 q ≠ .indifferent ∧
    latentState phi M 0 0 q ≠ .conflict ∧
    zeroResponse h beta phi M q = fun w => match w with
      | .prefer => scaledLink h beta (decisiveness phi M q)
      | .reverse => scaledLink h beta (-decisiveness phi M q)
      | .indifferent | .conflict => 0 := by sorry

end PluralismPairwise.Main
