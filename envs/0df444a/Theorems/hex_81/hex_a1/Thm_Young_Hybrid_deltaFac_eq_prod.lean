-- Prove2me | Theorems.hex_81.hex_a1.Thm_Young_Hybrid_deltaFac_eq_prod
-- name    : Young.Hybrid.deltaFac_eq_prod
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:02.01129+00:00
-- url     : https://prove2.me/theorems/81a137c6-2854-5b61-88c1-c9977437a518
-- title:
--   Lemma deltaFac_eq_prod (module DeltaSep)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem deltaFac_eq_prod (c d : ℕ) (s : ℂ) :
--       deltaFac c d s = ∏ p ∈ d.primeFactors, deltaLoc c s p
--   ```
--
--   It is used in the proofs of `Young.Hybrid.deltaFac_sep`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DeltaSep`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DeltaSep.lean#L37-L43

import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.deltaFac_eq_prod (c d : ℕ) (s : ℂ) :
    deltaFac c d s = ∏ p ∈ d.primeFactors, deltaLoc c s p := by sorry
