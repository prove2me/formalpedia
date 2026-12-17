-- Prove2me | Theorems.hex_b3.hex_9c.Thm_Young_Hybrid_zSeries_hasSum
-- name    : Young.Hybrid.zSeries_hasSum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:46.828269+00:00
-- url     : https://prove2.me/theorems/b39cee8d-f331-5d78-8fe4-a5ef1a92c1e5
-- title:
--   Lemma 5.1, the Euler product
-- statement:
--   **Lemma 5.1, the Euler product**: for $Re s > 1$, $\sum  zCoef c d n n^{-s} = \zeta (s) P(s) \nu _c(s) \delta _d(s)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L368-L383

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.zSeries_hasSum {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    HasSum (zTerm c d s) (zCont c d s) := by sorry
