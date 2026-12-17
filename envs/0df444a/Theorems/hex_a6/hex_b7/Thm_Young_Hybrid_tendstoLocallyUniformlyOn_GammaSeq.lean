-- Prove2me | Theorems.hex_a6.hex_b7.Thm_Young_Hybrid_tendstoLocallyUniformlyOn_GammaSeq
-- name    : Young.Hybrid.tendstoLocallyUniformlyOn_GammaSeq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:20.186471+00:00
-- url     : https://prove2.me/theorems/a6b7ad36-c150-521a-a849-7e2b76bc7d72
-- title:
--   Euler's limit is locally uniform on Re s > 0
-- statement:
--   Euler's limit is locally uniform on $Re s > 0$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaRatio`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaRatio.lean#L159-L178

import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

theorem Young.Hybrid.tendstoLocallyUniformlyOn_GammaSeq :
    TendstoLocallyUniformlyOn (fun n s ↦ Complex.GammaSeq s n) Complex.Gamma atTop
      {s : ℂ | 0 < s.re} := by sorry
