-- Prove2me | Theorems.hex_66.hex_7a.Thm_CVQKD_Discrete_tilt_comparison_iff
-- name    : CVQKD.Discrete.tilt_comparison_iff
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:15.765462+00:00
-- url     : https://prove2.me/theorems/667aed7f-0ae4-53d7-beba-4cccb7b3d6e2
-- title:
--   tilt comparison iff (Discrete.InverseRow)
-- statement:
--   In the `CVQKD.Discrete.InverseRow` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.tilt_comparison_iff`) establishes the formalized property **tilt comparison iff** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Division of the number row by the positive square root on its dense range. The extension is an explicit continuous linear map.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 6, importing 6 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.tilt_comparison_iff` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.tilt_comparison_iff {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (B : Levels m →L[ℂ] E) {c : ℝ} (hc : 0 ≤ c) : (∀ v : Mode, ‖(Real.exp (-g / 2) : ℂ) • B (numberExtract m v)‖ ^ 2 ≤ c * (inner ℂ v (tiltEffect d w g v)).re) ↔ ‖B.comp (inverseFactor m d w)‖ ^ 2 ≤ c`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/InverseRow.lean#L96-L120

import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_8c.hex_98.Def_CVQKD_Discrete_InverseRow
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_fa.hex_85.Def_CVQKD_TraceClass_PositiveBasis

noncomputable section
/-! Division of the number row by the positive square root on its dense
range. The extension is an explicit continuous linear map. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete
open ContinuousLinearMap CVQKD.TraceClass
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {m : ℕ}

theorem CVQKD.Discrete.tilt_comparison_iff {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (B : Levels m →L[ℂ] E)
    {c : ℝ} (hc : 0 ≤ c) :
    (∀ v : Mode, ‖(Real.exp (-g / 2) : ℂ) • B (numberExtract m v)‖ ^ 2 ≤
        c * (inner ℂ v (tiltEffect d w g v)).re) ↔
      ‖B.comp (inverseFactor m d w)‖ ^ 2 ≤ c := by sorry
