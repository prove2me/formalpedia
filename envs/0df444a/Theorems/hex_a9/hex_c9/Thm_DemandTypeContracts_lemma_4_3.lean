-- Prove2me | Theorems.hex_a9.hex_c9.Thm_DemandTypeContracts_lemma_4_3
-- name    : DemandTypeContracts.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:03.193418+00:00
-- url     : https://prove2.me/theorems/a9c9eaef-5bcc-5010-9d93-c222ae8ad02c
-- title:
--   Lemma 4.3 — best-response cost is nondecreasing
-- statement:
--   For a success-probability function (monotone, values in [0,1]), nonnegative costs and contract shares 0 ≤ α1 < α2, every best response at α1 costs no more than every best response at α2.
--
--   Differences from the source:
--   - generalization: the tie-broken best responses S_α for α ∈ [0,1] → arbitrary best responses at any 0 ≤ α1 < α2; reason: the inequality holds for every pair of maximizers, so it specializes to the source claim
--   - reading: a success probability function f : 2^[n] → [0,1] (p. 6) → a monotone function with values in [0,1] (IsSuccessProbability); reason: the paper states on p. 7 that it focuses on monotone set functions; this is the standing universe of every result
-- source:
--   arXiv:2604.15125v1, Lemma 4.3, p. 17

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma 4.3, p. 17. -/
theorem lemma_4_3 :
    ∀ {n : ℕ} (f : Valuation n) (c : Price n) (alpha1 alpha2 : ℝ) (S1 S2 : Bundle n),
      IsSuccessProbability f → priceNonnegative c → 0 ≤ alpha1 → alpha1 < alpha2 →
      IsAgentBestResponse f c alpha1 S1 → IsAgentBestResponse f c alpha2 S2 →
      bundleCost c S1 ≤ bundleCost c S2 := by sorry

end DemandTypeContracts
