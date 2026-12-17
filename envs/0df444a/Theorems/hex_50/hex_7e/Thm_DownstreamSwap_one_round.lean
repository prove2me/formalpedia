-- Prove2me | Theorems.hex_50.hex_7e.Thm_DownstreamSwap_one_round
-- name    : DownstreamSwap.one_round
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:36:44.388088+00:00
-- url     : https://prove2.me/theorems/507e84c9-47b3-5c9a-ad34-4492af749c35
-- title:
--   One-round oblivious forecasting in affine dimension at most two
-- statement:
--   For a nonempty compact convex prediction space $C$ of affine dimension at most two, there is a one-round forecaster such that against any independent randomized outcome in $C$, with probability at least $1-\delta$, the transcript belongs to $C$ and simultaneously for all action counts,
--   $$
--   \mathrm{MDSR}_{\pi_1}(k)\le 2\sqrt{\ln(1/\delta)}.
--   $$
--   This supplies the retained one-round boundary case of the corrected Theorem 4.
-- source:
--   Prove2Me corrected DownstreamSwap.theorem_4, formalization note on T=1 and uniform forecasting, https://prove2.me/theorems/a77b4475-5460-54f5-bdad-a4f936292254; Rivkin et al., https://arxiv.org/pdf/2606.29533v1, Theorem 4, p. 9.

import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_dc.hex_19.Def_DownstreamSwap_Protocol

namespace DownstreamSwap

theorem one_round (d : ℕ) (hd : 1 ≤ d) (C : Set ((Fin d → ℝ))) (hne : C.Nonempty)
    (hc : Convex ℝ C) (hk : IsCompact C)
    (hdim : Module.finrank ℝ (vectorSpan ℝ C) ≤ 2) :
    ∃ F : Strategy d, IsStrategyIn C F ∧ ∀ A : Strategy d, IsStrategyIn C A →
      ∀ δ : ℝ, 0 < δ →
        law F A 1 {π | ¬ ((∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) ∧
          ∀ (k : ℕ) [NeZero k], mdsr C k π ≤ 2 * Real.sqrt (Real.log (1/δ)))} ≤ ENNReal.ofReal δ := by sorry

end DownstreamSwap
