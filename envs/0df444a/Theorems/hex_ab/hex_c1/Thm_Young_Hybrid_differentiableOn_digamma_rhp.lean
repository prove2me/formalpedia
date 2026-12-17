-- Prove2me | Theorems.hex_ab.hex_c1.Thm_Young_Hybrid_differentiableOn_digamma_rhp
-- name    : Young.Hybrid.differentiableOn_digamma_rhp
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:18.525749+00:00
-- url     : https://prove2.me/theorems/abc11d73-9f36-5d2c-9285-a24555477f8d
-- title:
--   Lemma differentiableOn_digamma_rhp (module GammaRatio)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem differentiableOn_digamma_rhp : DifferentiableOn ℂ Complex.digamma rhp
--   ```
--
--   It is used in the proofs of `Young.Hybrid.Gamma_horiz`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaRatio`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaRatio.lean#L483-L486

import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

theorem Young.Hybrid.differentiableOn_digamma_rhp : DifferentiableOn ℂ Complex.digamma rhp := by sorry
