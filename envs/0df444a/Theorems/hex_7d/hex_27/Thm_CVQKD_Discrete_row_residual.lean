-- Prove2me | Theorems.hex_7d.hex_27.Thm_CVQKD_Discrete_row_residual
-- name    : CVQKD.Discrete.row_residual
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:54.412886+00:00
-- url     : https://prove2.me/theorems/7d272f5f-7050-5f29-aaff-bc77090f0edb
-- title:
--   row residual (Discrete.Moment.Rows)
-- statement:
--   In the `CVQKD.Discrete.Moment.Rows` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.row_residual`) establishes the following result: The residual of a positive left eigendirection factors through the conditional density, including when that density has a kernel.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 3 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.row_residual` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.row_residual (u : H) {s : ℝ} (hs : 0 < s) (hu : S u = (s:ℂ) • u) : ∃ z : H, adjoint A u - jointAdjoint hS A u = adjoint A z ∧ ∀ e : H, ∀ q : ℝ, 0 ≤ q → A (adjoint A e) = (q:ℂ) • e → inner ℂ e z = ((q/(s+q) : ℝ):ℂ) * inner ℂ e u`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Moment/Rows.lean#L46-L71

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

theorem CVQKD.Discrete.row_residual (u : H) {s : ℝ} (hs : 0 < s) (hu : S u = (s:ℂ) • u) :
    ∃ z : H, adjoint A u - jointAdjoint hS A u = adjoint A z ∧
      ∀ e : H, ∀ q : ℝ, 0 ≤ q → A (adjoint A e) = (q:ℂ) • e →
        inner ℂ e z = ((q/(s+q) : ℝ):ℂ) * inner ℂ e u := by sorry
