-- Prove2me | Theorems.hex_a3.hex_dc.Thm_Young_Hybrid_peetre
-- name    : Young.Hybrid.peetre
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:44.01938+00:00
-- url     : https://prove2.me/theorems/a3dcb4de-8ed2-5773-b8dc-05b6ab3bc5c2
-- title:
--   (1 + |y r|/2)^{-e} <= (1 + |y|)^e (1 + |r|)^{-e} 2^e for e >= 0 (Peetre)
-- statement:
--   $(1 + |y ± r|/2)^{-e} \le  (1 + |y|)^e (1 + |r|)^{-e} 2^e$ for $e \ge  0$ (Peetre).
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaFactor`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaFactor.lean#L224-L244

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set Metric
open Young
open Young.Hybrid

theorem Young.Hybrid.peetre {y r e : ℝ} (he : 0 ≤ e) (t : ℝ) (ht : |t| = |y + r| ∨ |t| = |y - r|) :
    (1 + |t / 2|) ^ (-e) ≤ 2 ^ e * (1 + |y|) ^ e * (1 + |r|) ^ (-e) := by sorry
