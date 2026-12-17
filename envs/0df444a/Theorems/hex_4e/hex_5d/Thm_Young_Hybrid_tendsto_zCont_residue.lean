-- Prove2me | Theorems.hex_4e.hex_5d.Thm_Young_Hybrid_tendsto_zCont_residue
-- name    : Young.Hybrid.tendsto_zCont_residue
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:53.747245+00:00
-- url     : https://prove2.me/theorems/4e5dc823-f247-5b75-9c27-cedace71b771
-- title:
--   The residue at s = 1
-- statement:
--   **The residue at $s = 1$**: $(s - 1) zCont c d s \to  P(1) \nu _c(1) \delta _d(1)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L419-L431

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.tendsto_zCont_residue (c d : ℕ) :
    Tendsto (fun s ↦ (s - 1) * zCont c d s) (𝓝[≠] 1)
      (𝓝 (eProd 1 * nuFac c 1 * deltaFac c d 1)) := by sorry
