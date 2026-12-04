-- Prove2me | Theorems.hex_d0.hex_d0.Thm_NearlyOptimalListLabeling_lemma10
-- name    : NearlyOptimalListLabeling.lemma10
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T21:50:42.037102+00:00
-- url     : https://prove2.me/theorems/d0d024f3-8bfa-5499-83a8-72af10937769
-- title:
--   Lemma 10 — the See-Saw Lemma
-- statement:
--   For a non-leaf subproblem whose initial free fraction is at most $1/2$, sample the scale as in §4 and choose an insertion uniformly from its fixed, nonempty lifetime stream. Then
--   $$
--   \mathbb E[\Delta^2]\le \frac{100 k_{\max}}{\beta}\mathbb E[\Delta]+2^{-k_{\max}}.
--   $$
--
--   This form uses the local finite-stream experiment with the same quota and scale distribution as the running algorithm.
--
--   **Formalization note.** The local experiment requires positive capacity, base width and scale count, nonempty arrivals within quota and capacity, $\beta\ge1000k_{\max}$, and $\alpha_{\mathrm{eff}}=m/w_0\ge100\beta$. This makes the sufficiently large parameters in §§4 and 6 concrete. The increment keeps the routing sign even within a single window.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §§5.2 and 6, pp. 12–13. https://arxiv.org/pdf/2405.00807v1#page=13

import Definitions.hex_56.hex_22.Def_NearlyOptimalListLabeling_Windows

namespace NearlyOptimalListLabeling

theorem lemma10 (E : WindowExperiment) (hfit : E.Fits)
    (hne : 0 < E.directions.length) (hbeta : 1000 * E.maxScale ≤ E.beta)
    (halpha : 100 * E.beta ≤ E.effectiveAlpha) (hdense : E.initialFree ≤ 1 / 2) :
    E.moment (fun k v => E.drift k v ^ 2) ≤
      (100 * E.maxScale / E.beta) * E.moment (fun k v => E.drift k v) +
        (1 / 2 : ℝ) ^ E.maxScale := by sorry

end NearlyOptimalListLabeling
