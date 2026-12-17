-- Prove2me | Theorems.hex_90.hex_63.Thm_Young_Hybrid_inner_complex_real
-- name    : Young.Hybrid.inner_complex_real
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:53.756462+00:00
-- url     : https://prove2.me/theorems/90631a3f-7294-5d89-86bb-35a8b2573c32
-- title:
--   Lemma inner_complex_real (module Separation)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem inner_complex_real (w z : ℂ) : inner ℝ w z = w.re * z.re + w.im * z.im
--   ```
--
--   It is used in the proofs of `Young.Hybrid.fourierChar_inner_ptSep`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L39-L41

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.inner_complex_real (w z : ℂ) : inner ℝ w z = w.re * z.re + w.im * z.im := by sorry
