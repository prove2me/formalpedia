-- Prove2me | Theorems.hex_5e.hex_e0.Thm_NearlyOptimalListLabeling_corollary11
-- name    : NearlyOptimalListLabeling.corollary11
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T21:56:45.397444+00:00
-- url     : https://prove2.me/theorems/5ee08b4c-d9b1-539f-a86d-367b8953cc62
-- title:
--   Corollary 11 — moment bound for the stopped increment
-- statement:
--   For a fixed nonempty stream into a non-leaf subproblem, let $\widehat{\Delta}$ agree with $\Delta$ when the initial free fraction is at most $1/2$ and be zero otherwise. Under the joint scale and insertion law,
--   $$
--   \mathbb E[\widehat{\Delta}^{\,2}]\le(100 k_{\max}/\beta)\mathbb E[\widehat{\Delta}]+2^{-k_{\max}}.
--   $$
--
--   The cutoff lets the same estimate apply below and above the initial occupancy threshold.
--
--   **Formalization note.** The nonempty-stream, fit, and tuning assumptions are those of the local form of Lemma 10. The branch with initial free fraction exactly $1/2$ uses the original increment, following the cutoff in §5.2.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §5.2, p. 13. https://arxiv.org/pdf/2405.00807v1#page=14

import Definitions.hex_56.hex_22.Def_NearlyOptimalListLabeling_Windows

namespace NearlyOptimalListLabeling

theorem corollary11 (E : WindowExperiment) (hfit : E.Fits)
    (hne : 0 < E.directions.length) (hbeta : 1000 * E.maxScale ≤ E.beta)
    (halpha : 100 * E.beta ≤ E.effectiveAlpha) :
    E.moment (fun k v => E.stoppedDrift k v ^ 2) ≤
      (100 * E.maxScale / E.beta) * E.moment (fun k v => E.stoppedDrift k v) +
        (1 / 2 : ℝ) ^ E.maxScale := by sorry

end NearlyOptimalListLabeling
