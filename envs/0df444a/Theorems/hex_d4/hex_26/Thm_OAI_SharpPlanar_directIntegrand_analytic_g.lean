-- Prove2me | Theorems.hex_d4.hex_26.Thm_OAI_SharpPlanar_directIntegrand_analytic_g
-- name    : OAI.SharpPlanar.directIntegrand_analytic_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-07T23:14:08.509643+00:00
-- url     : https://prove2.me/theorems/d42665ad-a1d6-469f-8214-112c1f134060
-- title:
--   OAI.SharpPlanar.directIntegrand_analytic_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.directIntegrand_analytic` of [lean/OAI/Analysis/PlanarPacking/Quadrature.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Quadrature.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar`, with `open Real Polynomial Finset MeasureTheory`, `open Polynomial.Chebyshev`, `open MeasureTheory Set`, `open scoped BigOperators`, `open MeasureTheory Set`):
--
--   ```lean
--   lemma directIntegrand_analytic_g (c d : ℕ → ℝ) (j : ℕ) (m y : ℝ) (ell : ℕ) :
--       DiffContOnCl ℂ (fun w => finiteDensity c d j (diskAffine j w) *
--         complexDirectFactor m y ell (diskAffine j w)) (Metric.ball 0 2)
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.diskAffine` and `OAI.SharpPlanar.finiteDensity` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.complexDirectFactor` (definitions bundle `OAIQ098G1643` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.directMoment_piece_average_error_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Quadrature.lean (declaration OAI.SharpPlanar.directIntegrand_analytic)

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_a8.hex_06.Def_OAIQ098G1643

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open Real Polynomial Finset MeasureTheory
open Polynomial.Chebyshev

open MeasureTheory Set
open scoped BigOperators

namespace SharpPlanar
open MeasureTheory Set

lemma directIntegrand_analytic_g (c d : ℕ → ℝ) (j : ℕ) (m y : ℝ) (ell : ℕ) :
    DiffContOnCl ℂ (fun w => finiteDensity c d j (diskAffine j w) *
      complexDirectFactor m y ell (diskAffine j w)) (Metric.ball 0 2) := by
  sorry

end SharpPlanar

end OAI
end
