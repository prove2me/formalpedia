-- Prove2me | Theorems.hex_99.hex_dd.Thm_CVQKD_Parallel_SourceReplacement_density_change
-- name    : CVQKD.Parallel.SourceReplacement.density_change
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:30.362199+00:00
-- url     : https://prove2.me/theorems/99dd8845-28e2-5ab9-ac6a-99d84da1b0dd
-- title:
--   density change (Parallel.SourceReplacement.Law)
-- statement:
--   In the `CVQKD.Parallel.SourceReplacement.Law` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.SourceReplacement.density_change`) establishes the following result: Density/Jacobian equality, with all normalization factors retained.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.SourceReplacement.density_change` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.SourceReplacement.density_change (n : ℕ) (p : Parameter) (x : Outcome n) : aliceDensity n p x = p.val ^ (2 * n) * gaussianDensity n (modulationVariance p) (preparation n p x)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/SourceReplacement/Law.lean#L169-L184

import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_27.hex_78.Def_CVQKD_Parallel_SourceReplacement_Law_GaussExt
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Exact ordinary-volume record law and its real change of variables to the
manuscript's normalized Gaussian modulation law. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open MeasureTheory
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem CVQKD.Parallel.SourceReplacement.density_change (n : ℕ) (p : Parameter) (x : Outcome n) :
    aliceDensity n p x = p.val ^ (2 * n) *
      gaussianDensity n (modulationVariance p) (preparation n p x) := by sorry
