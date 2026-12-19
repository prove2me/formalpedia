-- Prove2me | Theorems.hex_6d.hex_5a.Thm_CVQKD_Discrete_scoreFactor_exp
-- name    : CVQKD.Discrete.scoreFactor_exp
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:43.442321+00:00
-- url     : https://prove2.me/theorems/6d5ae963-97e0-515a-8b88-1f5d11dc7a8c
-- title:
--   score Factor exp (Discrete.OpticalScore)
-- statement:
--   In the `CVQKD.Discrete.OpticalScore` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.scoreFactor_exp`) establishes the formalized property **score Factor exp** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: The displaced single-mode inverse and the optimal comparison for a fixed complex record. All label maps act on the extracted coefficients only.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.scoreFactor_exp` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.scoreFactor_exp (m : ℕ) (s h a : ℝ) (y : ℂ) : scoreFactor m s h a y = levelMatrix (NormedSpace.exp ((-((s : ℂ) * a * y)) • creationMatrix m) * Matrix.diagonal (fun j : Fin m => (Real.sqrt (1 + s * h) : ℂ) ^ (j.val + 1)))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/OpticalScore.lean#L92-L96

import Definitions.hex_91.hex_72.Def_CVQKD_Discrete_CreationFactor
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_8c.hex_98.Def_CVQKD_Discrete_InverseRow
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore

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

theorem CVQKD.Discrete.scoreFactor_exp (m : ℕ) (s h a : ℝ) (y : ℂ) :
    scoreFactor m s h a y = levelMatrix
      (NormedSpace.exp ((-((s : ℂ) * a * y)) • creationMatrix m) *
        Matrix.diagonal (fun j : Fin m => (Real.sqrt (1 + s * h) : ℂ) ^ (j.val + 1))) := by sorry
