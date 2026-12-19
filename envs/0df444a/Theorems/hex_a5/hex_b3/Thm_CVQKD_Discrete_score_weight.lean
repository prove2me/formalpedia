-- Prove2me | Theorems.hex_a5.hex_b3.Thm_CVQKD_Discrete_score_weight
-- name    : CVQKD.Discrete.score_weight
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:49.745171+00:00
-- url     : https://prove2.me/theorems/a5b3d1fb-bc8a-5670-86b3-ef2a653eedfb
-- title:
--   score weight (Discrete.Protocol.Bessel)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Bessel` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.score_weight`) establishes the following result: The factor 4 comes only from the power of the invariant density.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 0 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.score_weight` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.score_weight (k : ℕ) {D J j a : ℝ} {w : ℂ} (hD : 0 < D) (hw : ‖w‖ ^ 2 * D ^ (k + 4) = 1) (hj : j * D ^ 4 = J ^ 2) (hcut : 1 ≤ a * (J ^ 2 * D ^ k)) : ‖w‖ ^ 2 ≤ a * j`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Bessel.lean#L75-L84

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
/-! Weighted Bessel synthesis and disjoint coefficient errors. -/
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal InnerProductSpace
open scoped NNReal
variable {X Y H G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {μ : Measure X} {ν : Measure Y}

theorem CVQKD.Discrete.score_weight (k : ℕ) {D J j a : ℝ} {w : ℂ}
    (hD : 0 < D) (hw : ‖w‖ ^ 2 * D ^ (k + 4) = 1)
    (hj : j * D ^ 4 = J ^ 2) (hcut : 1 ≤ a * (J ^ 2 * D ^ k)) :
    ‖w‖ ^ 2 ≤ a * j := by sorry
