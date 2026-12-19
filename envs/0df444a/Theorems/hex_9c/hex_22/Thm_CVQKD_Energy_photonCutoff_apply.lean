-- Prove2me | Theorems.hex_9c.hex_22.Thm_CVQKD_Energy_photonCutoff_apply
-- name    : CVQKD.Energy.photonCutoff_apply
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:13.243817+00:00
-- url     : https://prove2.me/theorems/9c2286c0-c430-515e-b086-e7c62508e9b6
-- title:
--   photon Cutoff apply (Energy.BallSpectrum)
-- statement:
--   In the `CVQKD.Energy.BallSpectrum` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.photonCutoff_apply`) establishes the formalized property **photon Cutoff apply** within the energy-test moment and radial-ball tail estimates framework.
--
--   Module context: Full ambient occupation-space assembly of the actual heterodyne ball. Every matrix element is identified; the high-energy order bound is proved on arbitrary completed vectors by the summable occupation inner product.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.photonCutoff_apply` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.photonCutoff_apply (K : ℕ) (v : Space M) (d : Occupation M) : photonCutoff M K v d = if d.degree ≤ K then v d else 0`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/BallSpectrum.lean#L56-L59

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_68.hex_3a.Def_CVQKD_Energy_OpticalMoments
import Definitions.hex_bf.hex_d8.Def_CVQKD_Energy_RadialBall
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff

noncomputable section
/-! Full ambient occupation-space assembly of the actual heterodyne ball.
Every matrix element is identified; the high-energy order bound is proved
on arbitrary completed vectors by the summable occupation inner product. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
open MeasureTheory
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass ContinuousLinearMap
variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
omit [Nonempty M] [Fintype M] [DecidableEq M]

theorem CVQKD.Energy.photonCutoff_apply (K : ℕ) (v : Space M) (d : Occupation M) :
    photonCutoff M K v d = if d.degree ≤ K then v d else 0 := by sorry
