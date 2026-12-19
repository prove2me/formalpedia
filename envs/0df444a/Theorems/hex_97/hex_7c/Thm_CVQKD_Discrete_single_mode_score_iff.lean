-- Prove2me | Theorems.hex_97.hex_7c.Thm_CVQKD_Discrete_single_mode_score_iff
-- name    : CVQKD.Discrete.single_mode_score_iff
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:33.118755+00:00
-- url     : https://prove2.me/theorems/977c712c-829f-549c-a997-694e8ddd2dbc
-- title:
--   single mode score iff (Discrete.OpticalScore)
-- statement:
--   In the `CVQKD.Discrete.OpticalScore` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.single_mode_score_iff`) establishes the following result: Sharp one-mode comparison at fixed y. For the protocol take L = √Z K. There is no invertibility requirement on L, nor any constraint on the labels.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 7, importing 7 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.single_mode_score_iff` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.single_mode_score_iff {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ) (labels : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) {c : ℝ} (hc : 0 ≤ c) : (∀ v : Mode, (∑ i, Real.exp (-s * opticalScore h a (labels i) y) * ‖L (numberExtract m v) i‖ ^ 2) ≤ c * ∫ x : ℂ, Real.exp (-s * opticalScore h a x y) / Real.pi * ‖inner ℂ (oneModeCoherent x) v‖ ^ 2) ↔ ‖(phasedMap s h a y labels L).comp (scoreFact...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/OpticalScore.lean#L143-L155

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_91.hex_72.Def_CVQKD_Discrete_CreationFactor
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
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
variable {m : ℕ}

theorem CVQKD.Discrete.single_mode_score_iff {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (labels : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) {c : ℝ} (hc : 0 ≤ c) :
    (∀ v : Mode, (∑ i, Real.exp (-s * opticalScore h a (labels i) y) *
      ‖L (numberExtract m v) i‖ ^ 2) ≤ c * ∫ x : ℂ,
        Real.exp (-s * opticalScore h a x y) / Real.pi * ‖inner ℂ (oneModeCoherent x) v‖ ^ 2) ↔
      ‖(phasedMap s h a y labels L).comp (scoreFactor m s h a y)‖ ^ 2 ≤ c := by sorry
