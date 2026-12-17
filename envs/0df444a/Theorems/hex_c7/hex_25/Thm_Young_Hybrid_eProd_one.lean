-- Prove2me | Theorems.hex_c7.hex_25.Thm_Young_Hybrid_eProd_one
-- name    : Young.Hybrid.eProd_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:18.413041+00:00
-- url     : https://prove2.me/theorems/c72545b0-57f9-5bc2-84b5-55d418c324fe
-- title:
--   P(1) = prod _p (1 + 1/(p(p-1))) = zeta(2)zeta(3)/zeta(6)
-- statement:
--   **$P(1) = \prod _p (1 + 1/(p(p-1))) = \zeta (2)\zeta (3)/\zeta (6)$.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L442-L483

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.eProd_one : eProd 1 = riemannZeta 2 * riemannZeta 3 / riemannZeta 6 := by sorry
