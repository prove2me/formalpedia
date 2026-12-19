-- Prove2me | Theorems.hex_88.hex_a1.Thm_CVQKD_HolevoScore_Score_gridRound_difference_psd
-- name    : CVQKD.HolevoScore.Score.gridRound_difference_psd
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:29:02.873593+00:00
-- url     : https://prove2.me/theorems/88a18f52-6489-5d04-b034-112376037529
-- title:
--   grid Round difference psd (HolevoScore.NormalizedRounding)
-- statement:
--   In the `CVQKD.HolevoScore.NormalizedRounding` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.HolevoScore.Score.gridRound_difference_psd`) establishes the following result: Symbolic determinant proof for the full complex Hermitian rounding difference.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.HolevoScore.Score.gridRound_difference_psd` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.HolevoScore.Score.gridRound_difference_psd (M : Score) {h : ℝ} (hh : 0 < h) : ((M.gridRound h).difference M).psd`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/NormalizedRounding.lean#L48-L63

import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_92.hex_dd.Def_CVQKD_HolevoScore_MajorantRounding
import Definitions.hex_6b.hex_e6.Def_CVQKD_HolevoScore_Normalized
import Definitions.hex_8a.hex_5a.Def_CVQKD_HolevoScore_NormalizedRounding

noncomputable section
/-! The manuscript's symbolic decimal-grid rule is checked before the exact
normalisation quotient is taken. No numerical estimate enters this construction. -/
open scoped ComplexOrder
open CVQKD
open CVQKD.HolevoScore
open CVQKD.Parallel.Probability JointHolevoPilot

theorem CVQKD.HolevoScore.Score.gridRound_difference_psd (M : Score) {h : ℝ} (hh : 0 < h) :
    ((M.gridRound h).difference M).psd := by sorry
