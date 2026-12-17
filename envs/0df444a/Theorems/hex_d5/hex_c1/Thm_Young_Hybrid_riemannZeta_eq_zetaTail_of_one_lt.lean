-- Prove2me | Theorems.hex_d5.hex_c1.Thm_Young_Hybrid_riemannZeta_eq_zetaTail_of_one_lt
-- name    : Young.Hybrid.riemannZeta_eq_zetaTail_of_one_lt
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:48.962739+00:00
-- url     : https://prove2.me/theorems/d5c108e9-cb78-5555-878c-3fbc86dc5267
-- title:
--   For Re s > 1
-- statement:
--   For $Re s > 1$: $\zeta (s) = s/(s-1) - s G(s)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L618-L648

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid
open MeasureTheory Set

theorem Young.Hybrid.riemannZeta_eq_zetaTail_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * zetaTail s := by sorry
