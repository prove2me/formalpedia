-- Prove2me | Theorems.hex_87.hex_3f.Thm_CVQKD_Discrete_scoreEffect_integrable
-- name    : CVQKD.Discrete.scoreEffect_integrable
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:42.912802+00:00
-- url     : https://prove2.me/theorems/873f1e2c-e60d-54f0-bf17-8fda5fdc3602
-- title:
--   score Effect integrable (Discrete.OpticalScore)
-- statement:
--   In the `CVQKD.Discrete.OpticalScore` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.scoreEffect_integrable`) establishes the formalized property **score Effect integrable** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: The displaced single-mode inverse and the optimal comparison for a fixed complex record. All label maps act on the extracted coefficients only.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.scoreEffect_integrable` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.scoreEffect_integrable {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ) (u v : Mode) : Integrable (fun x : ℂ => ((Real.exp (-s * opticalScore h a x y) / Real.pi : ℝ) : ℂ) * inner ℂ u (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/OpticalScore.lean#L57-L63

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_91.hex_72.Def_CVQKD_Discrete_CreationFactor
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_8c.hex_98.Def_CVQKD_Discrete_InverseRow
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
/-! The displaced single-mode inverse and the optimal comparison for a fixed
complex record. All label maps act on the extracted coefficients only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete
open ContinuousLinearMap

theorem CVQKD.Discrete.scoreEffect_integrable {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (u v : Mode) : Integrable (fun x : ℂ =>
      ((Real.exp (-s * opticalScore h a x y) / Real.pi : ℝ) : ℂ) *
        inner ℂ u (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v) := by sorry
