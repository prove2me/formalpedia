-- Prove2me | Theorems.hex_86.hex_b2.Thm_CVQKD_Energy_integral_ball_opticalCoeff_inner_opticalMeasure
-- name    : CVQKD.Energy.integral_ball_opticalCoeff_inner_opticalMeasure
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:38.820205+00:00
-- url     : https://prove2.me/theorems/86b25dc1-abd2-5e52-993b-e17e98b8d5c2
-- title:
--   integral ball optical Coeff inner optical Measure (Energy.BallMoments)
-- statement:
--   In the `CVQKD.Energy.BallMoments` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.integral_ball_opticalCoeff_inner_opticalMeasure`) establishes the following result: With the original `π^-m` optical measure, diagonal ball eigenvalues are exactly the Gamma CDF, with no residual volume factor.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 2, importing 8 definition bundles and 7 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.integral_ball_opticalCoeff_inner_opticalMeasure` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.integral_ball_opticalCoeff_inner_opticalMeasure (d e : Occupation M) (R : ℝ) : (∫ α in amplitudeBall M R, conj (opticalCoeff α d) * opticalCoeff α e ∂opticalMeasure M) = if d = e then (photonBallTail (Fintype.card M) d.degree R : ℂ) else 0`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/BallMoments.lean#L68-L81

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_68.hex_3a.Def_CVQKD_Energy_OpticalMoments
import Definitions.hex_bf.hex_d8.Def_CVQKD_Energy_RadialBall
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture

noncomputable section
/-! Actual optical ball matrix elements, including every off-diagonal.
The sphere factor is determined from the existing full optical moments,
never imposed as a spectral property of an abstract effect. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne
variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

theorem CVQKD.Energy.integral_ball_opticalCoeff_inner_opticalMeasure (d e : Occupation M) (R : ℝ) :
    (∫ α in amplitudeBall M R, conj (opticalCoeff α d) * opticalCoeff α e ∂opticalMeasure M) =
      if d = e then (photonBallTail (Fintype.card M) d.degree R : ℂ) else 0 := by sorry
