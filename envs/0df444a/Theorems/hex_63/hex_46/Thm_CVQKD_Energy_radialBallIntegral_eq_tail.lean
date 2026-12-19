-- Prove2me | Theorems.hex_63.hex_46.Thm_CVQKD_Energy_radialBallIntegral_eq_tail
-- name    : CVQKD.Energy.radialBallIntegral_eq_tail
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:12.457428+00:00
-- url     : https://prove2.me/theorems/634682de-677e-5318-a3fb-90476838e34a
-- title:
--   radial Ball Integral eq tail (Energy.RadialBall)
-- statement:
--   In the `CVQKD.Energy.RadialBall` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.radialBallIntegral_eq_tail`) establishes the following result: The normalized diagonal radial factor is the existing Gamma CDF.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.radialBallIntegral_eq_tail` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.radialBallIntegral_eq_tail {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (R : ℝ) : radialBallIntegral m (2 * L) R = ((m + L - 1).factorial : ℝ) / 2 * photonBallTail m L R`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/RadialBall.lean#L44-L51

import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_2a.hex_d5.Def_CVQKD_Energy_GammaTail
import Definitions.hex_bf.hex_d8.Def_CVQKD_Energy_RadialBall

noncomputable section
/-! Squared-radius substitution for the actual Gaussian optical ball.
The closed radial boundary and the inclusive photon cutoff are kept explicit. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open CVQKD
open CVQKD.Energy

theorem CVQKD.Energy.radialBallIntegral_eq_tail {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (R : ℝ) :
    radialBallIntegral m (2 * L) R =
      ((m + L - 1).factorial : ℝ) / 2 * photonBallTail m L R := by sorry
