-- Prove2me | Theorems.hex_a3.hex_af.Thm_CVQKD_Energy_opticalCoeff_pair_integral_polar
-- name    : CVQKD.Energy.opticalCoeff_pair_integral_polar
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:08.110129+00:00
-- url     : https://prove2.me/theorems/a3af11a8-0fab-5998-967c-7693a06bf1d6
-- title:
--   optical Coeff pair integral polar (Energy.OpticalMoments)
-- statement:
--   In the `CVQKD.Energy.OpticalMoments` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.opticalCoeff_pair_integral_polar`) establishes the following result: The same angular moment as in the ball is fixed by the full, already proved occupation-coefficient orthogonality relation.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 5 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.opticalCoeff_pair_integral_polar` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.opticalCoeff_pair_integral_polar (d e : Occupation M) : (∫ α : Amplitudes M, conj (opticalCoeff α d) * opticalCoeff α e) = (radialGaussianMoment (Fintype.card M) (d.degree + e.degree) : ℂ) * angularCoeffMoment d e`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/OpticalMoments.lean#L89-L108

import Definitions.hex_2a.hex_d5.Def_CVQKD_Energy_GammaTail
import Definitions.hex_68.hex_3a.Def_CVQKD_Energy_OpticalMoments
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent

noncomputable section
/-! Exact ball moments of the already constructed ordinary optical occupation
coefficients. Polar disintegration reduces the radial integral to Gamma;
the existing full optical moments fix every angular factor, including zero
off-diagonal factors. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne
variable {M : Type*} [Fintype M] [DecidableEq M]
variable [Nonempty M]
omit [DecidableEq M]

theorem CVQKD.Energy.opticalCoeff_pair_integral_polar (d e : Occupation M) :
    (∫ α : Amplitudes M, conj (opticalCoeff α d) * opticalCoeff α e) =
      (radialGaussianMoment (Fintype.card M) (d.degree + e.degree) : ℂ) *
        angularCoeffMoment d e := by sorry
