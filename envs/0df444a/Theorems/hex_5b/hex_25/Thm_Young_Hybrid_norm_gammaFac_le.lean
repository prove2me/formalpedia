-- Prove2me | Theorems.hex_5b.hex_25.Thm_Young_Hybrid_norm_gammaFac_le
-- name    : Young.Hybrid.norm_gammaFac_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:02.263344+00:00
-- url     : https://prove2.me/theorems/5b25bf14-dffd-5a25-ac51-a279a05e5d4b
-- title:
--   Size of the gamma factor
-- statement:
--   **Size of the gamma factor** for $0 < \sigma _0 \le  \sigma  \le  1/2$: $|\gamma _s(r)| \le  C (1 + |y|) (1 + |r|)^{2\sigma  - 1}$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaFactor`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaFactor.lean#L246-L301

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set Metric
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_gammaFac_le {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ y r : ℝ, σ₀ ≤ σ → σ ≤ 1 / 2 →
      ‖gammaFac (σ + y * Complex.I) r‖ ≤ C * (1 + |y|) * (1 + |r|) ^ (2 * σ - 1) := by sorry
