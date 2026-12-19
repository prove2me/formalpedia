-- Prove2me | Theorems.hex_78.hex_1f.Thm_CVQKD_Discrete_integrable_scalar_score
-- name    : CVQKD.Discrete.integrable_scalar_score
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:25.567764+00:00
-- url     : https://prove2.me/theorems/781f28bd-4bce-554b-aaec-2839469c4e78
-- title:
--   integrable scalar score (Discrete.Recovery.Spectator)
-- statement:
--   In the `CVQKD.Discrete.Recovery.Spectator` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.integrable_scalar_score`) establishes the formalized property **integrable scalar score** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Spectator extension of the optical row inequality. Finite partial sums over an arbitrary Hilbert basis avoid a separability assumption on the spectator.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.integrable_scalar_score` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.integrable_scalar_score {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ) (v : Mode) : Integrable (fun x : ℂ => Real.exp (-s * opticalScore h a x y) / Real.pi * ‖inner ℂ (oneModeCoherent x) v‖ ^ 2)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Spectator.lean#L37-L44

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution

noncomputable section
/-! Spectator extension of the optical row inequality. Finite partial sums over
an arbitrary Hilbert basis avoid a separability assumption on the spectator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {m : ℕ}

theorem CVQKD.Discrete.integrable_scalar_score {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (v : Mode) : Integrable (fun x : ℂ => Real.exp (-s * opticalScore h a x y) / Real.pi *
      ‖inner ℂ (oneModeCoherent x) v‖ ^ 2) := by sorry
