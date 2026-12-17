-- Prove2me | Theorems.hex_86.hex_c7.Thm_Young_Hybrid_isBounded_boxSep
-- name    : Young.Hybrid.isBounded_boxSep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:15.708989+00:00
-- url     : https://prove2.me/theorems/86c7643a-b5bf-5b6e-934d-027da360d2c4
-- title:
--   Lemma isBounded_boxSep (module Separation)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem isBounded_boxSep : Bornology.IsBounded boxSep
--   ```
--
--   It is used in the proofs of `Young.Hybrid.isCompact_boxSep`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L470-L485

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.isBounded_boxSep : Bornology.IsBounded boxSep := by sorry
