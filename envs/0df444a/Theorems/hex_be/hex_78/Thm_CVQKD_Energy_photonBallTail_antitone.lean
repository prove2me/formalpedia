-- Prove2me | Theorems.hex_be.hex_78.Thm_CVQKD_Energy_photonBallTail_antitone
-- name    : CVQKD.Energy.photonBallTail_antitone
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:49.316527+00:00
-- url     : https://prove2.me/theorems/be785ee3-d4f9-5432-9548-60938ce67418
-- title:
--   photon Ball Tail antitone (Energy.GammaTail)
-- statement:
--   In the `CVQKD.Energy.GammaTail` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.photonBallTail_antitone`) establishes the formalized property **photon Ball Tail antitone** within the energy-test moment and radial-ball tail estimates framework.
--
--   Module context: The exact integer-shape Gamma tail, using the pinned Gamma probability measure and its CDF. Only the scalar integral and recurrence needed by the actual optical ball calculation are developed here.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.photonBallTail_antitone` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.photonBallTail_antitone {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 ≤ R) : Antitone (fun L : ℕ => photonBallTail m L R)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/GammaTail.lean#L109-L114

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_2a.hex_d5.Def_CVQKD_Energy_GammaTail

noncomputable section
/-! The exact integer-shape Gamma tail, using the pinned Gamma probability
measure and its CDF. Only the scalar integral and recurrence needed by the
actual optical ball calculation are developed here. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MeasureTheory Set ProbabilityTheory
open CVQKD
open CVQKD.Energy

theorem CVQKD.Energy.photonBallTail_antitone {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 ≤ R) :
    Antitone (fun L : ℕ => photonBallTail m L R) := by sorry
