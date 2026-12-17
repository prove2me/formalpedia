-- Prove2me | Theorems.hex_80.hex_eb.Thm_Young_Hybrid_Gamma_horiz
-- name    : Young.Hybrid.Gamma_horiz
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:24.829688+00:00
-- url     : https://prove2.me/theorems/80eb22c7-a03c-5276-a67d-a4d79e8117b0
-- title:
--   Gamma along a horizontal segment
-- statement:
--   $Γ$ along a horizontal segment: $Γ(a + ib) = Γ(a' + ib) exp(\int _{a'}^{a} \psi (x + ib) dx)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaRatio`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaRatio.lean#L505-L545

import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

theorem Young.Hybrid.Gamma_horiz (b : ℝ) {a a' : ℝ} (ha' : 0 < a') (haa : a' ≤ a) :
    Complex.Gamma (a + b * Complex.I) = Complex.Gamma (a' + b * Complex.I) *
      Complex.exp (∫ x in a'..a, Complex.digamma (x + b * Complex.I)) := by sorry
