-- Prove2me | Theorems.hex_b9.hex_32.Thm_Young_Hybrid_differentiableAt_zetaTail
-- name    : Young.Hybrid.differentiableAt_zetaTail
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:39.616753+00:00
-- url     : https://prove2.me/theorems/b932a813-d259-5c4b-8dec-3b81a84eefad
-- title:
--   G is holomorphic on Re s > 0
-- statement:
--   **$G$ is holomorphic on $Re s > 0$.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L596-L616

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid
open MeasureTheory Set

theorem Young.Hybrid.differentiableAt_zetaTail {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ zetaTail s := by sorry
