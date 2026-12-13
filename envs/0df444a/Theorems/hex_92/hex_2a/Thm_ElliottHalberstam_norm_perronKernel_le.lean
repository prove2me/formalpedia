-- Prove2me | Theorems.hex_92.hex_2a.Thm_ElliottHalberstam_norm_perronKernel_le
-- name    : ElliottHalberstam.norm_perronKernel_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:00:23.787602+00:00
-- url     : https://prove2.me/theorems/922a6e73-945a-5791-b02e-716dbaf60e09
-- title:
--   Quadratic decay of the Perron kernel
-- statement:
--   For $c \ge 1$ and $\xi \in \mathbb{R}$,
--   $$|K_c(\xi)| \le 4\,(1 + |\xi|)^{-2},$$
--   where $K_c(\xi) = \dfrac{1}{(c + 2\pi i\xi)(c + 1 + 2\pi i\xi)}$ (`perronKernel`).
--
--   _Role:_ makes the Perron kernel integrable.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PerronKernel.lean#L103-L114

import Mathlib
import Definitions.hex_b1.hex_b6.Def_EH_PerronKernel

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam

theorem ElliottHalberstam.norm_perronKernel_le {c : ℝ} (hc : 1 ≤ c) (ξ : ℝ) :
    ‖perronKernel c ξ‖ ≤ 4 * (1 + ‖ξ‖) ^ (-(2 : ℝ)) := by sorry
