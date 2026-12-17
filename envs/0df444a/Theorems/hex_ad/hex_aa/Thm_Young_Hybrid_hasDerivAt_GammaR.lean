-- Prove2me | Theorems.hex_ad.hex_aa.Thm_Young_Hybrid_hasDerivAt_GammaR
-- name    : Young.Hybrid.hasDerivAt_GammaR
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:49.745296+00:00
-- url     : https://prove2.me/theorems/adaafcaf-533f-5bed-9b81-7fc7fb39eb87
-- title:
--   Lemma hasDerivAt_GammaR (module GammaDeriv)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem hasDerivAt_Gammaℝ {z : ℂ} (hz : 0 < z.re) :
--       HasDerivAt Complex.Gammaℝ (Complex.Gammaℝ z *
--         (Complex.digamma (z / 2) / 2 - Complex.log Real.pi / 2)) z
--   ```
--
--   It is used in the proofs of `Young.Hybrid.continuous_gammaFac_dual`, `Young.Hybrid.differentiableOn_gammaFac_dual`, `Young.Hybrid.hasDerivAt_GammaR_lin`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaDeriv`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaDeriv.lean#L141-L159

import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology Set Metric
open Young
open Young.Hybrid

theorem Young.Hybrid.hasDerivAt_GammaR {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Complex.Gammaℝ (Complex.Gammaℝ z *
      (Complex.digamma (z / 2) / 2 - Complex.log Real.pi / 2)) z := by sorry
