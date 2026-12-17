-- Prove2me | Theorems.hex_d0.hex_f4.Thm_DownstreamSwap_lemma_7
-- name    : DownstreamSwap.lemma_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:55.554054+00:00
-- url     : https://prove2.me/theorems/d0f476ab-7560-5fe3-b02c-fdbe68832bc3
-- title:
--   Lemma 7 — $\frac1d(\mathrm{ECE}/T)^2\le K_2/T\le\mathrm{ECE}/T$
-- statement:
--   Let $C\subseteq[0,1]^d$ be a convex compact prediction space. For every transcript $\pi_T$ in $C$,
--   $$\frac1d\Big(\frac{\mathrm{ECE}(\pi_T)}{T}\Big)^2\le\frac{K_2(\pi_T)}{T}\le\frac{\mathrm{ECE}(\pi_T)}{T}.$$
--
--   Differences from the source: none.
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Lemma 7, p. 16

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_1e.hex_f6.Def_DownstreamSwap_Calibration

namespace DownstreamSwap

/-- **Lemma 7** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Lemma 7, p. 16). Consider a prediction space `C ⊆ [0,1]^d`. For any
transcript `π_T`, `(1/d)(ECE(π_T)/T)² ≤ K2(π_T)/T ≤ ECE(π_T)/T`.

**Formalization Note.**
* `C` is a convex compact subset of `[0,1]^d` (Section 1.1) and the transcript lies in `C`.
* Both inequalities are stated. Real division: for `T = 0` or `d = 0` every side is `0`
  (all sums are empty), so no `T ≥ 1`, `d ≥ 1` hypothesis is needed.
-/
theorem lemma_7 (d T : ℕ) (C : Set (Fin d → ℝ)) (hconv : Convex ℝ C) (hcomp : IsCompact C)
    (hcube : C ⊆ cube d) (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ))
    (hπ : ∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) :
    1 / (d : ℝ) * (ece π / T) ^ 2 ≤ k2 π / T ∧ k2 π / T ≤ ece π / T := by sorry

end DownstreamSwap
