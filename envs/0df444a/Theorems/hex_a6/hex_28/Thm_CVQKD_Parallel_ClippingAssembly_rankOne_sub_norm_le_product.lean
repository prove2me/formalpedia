-- Prove2me | Theorems.hex_a6.hex_28.Thm_CVQKD_Parallel_ClippingAssembly_rankOne_sub_norm_le_product
-- name    : CVQKD.Parallel.ClippingAssembly.rankOne_sub_norm_le_product
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:24.296244+00:00
-- url     : https://prove2.me/theorems/a628ffdb-306c-591a-aafe-9c370bcd15f5
-- title:
--   rank One sub norm le product (Parallel.ClippingAssembly.Gentle)
-- statement:
--   In the `CVQKD.Parallel.ClippingAssembly.Gentle` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.ClippingAssembly.rankOne_sub_norm_le_product`) establishes the following result: Rank-one difference estimate in the actual trace norm.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.ClippingAssembly.rankOne_sub_norm_le_product` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.ClippingAssembly.rankOne_sub_norm_le_product (v w : H) : ‖rankOneHermitian v - rankOneHermitian w‖ ≤ ‖v - w‖ * ‖v + w‖`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/ClippingAssembly/Gentle.lean#L86-L98

import Definitions.hex_b6.hex_b3.Def_CVQKD_Parallel_ClippingAssembly_Gentle
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity

noncomputable section
/-! Homogeneous rank-one disturbance in the genuine, unhalved Hermitian
trace norm. The Hilbert space is arbitrary and complete. No bound on the
norm of the input vector, finite-dimensional reduction, or commutation of
independent filters is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace NormedSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem CVQKD.Parallel.ClippingAssembly.rankOne_sub_norm_le_product (v w : H) :
    ‖rankOneHermitian v - rankOneHermitian w‖ ≤ ‖v - w‖ * ‖v + w‖ := by sorry
