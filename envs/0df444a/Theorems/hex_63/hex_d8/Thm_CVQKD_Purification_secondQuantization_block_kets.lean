-- Prove2me | Theorems.hex_63.hex_d8.Thm_CVQKD_Purification_secondQuantization_block_kets
-- name    : CVQKD.Purification.secondQuantization_block_kets
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:34.589944+00:00
-- url     : https://prove2.me/theorems/63d8493b-be1b-525a-a68b-8bb68addb2f3
-- title:
--   second Quantization block kets (Purification.TensorAction)
-- statement:
--   In the `CVQKD.Purification.TensorAction` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.secondQuantization_block_kets`) establishes the formalized property **second Quantization block kets** within the purification, Haar twirling, and completely positive map constructions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.secondQuantization_block_kets` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.secondQuantization_block_kets (U : Matrix.unitaryGroup M ℂ) (V : Matrix.unitaryGroup N ℂ) (a : Occupation M) (b : Occupation N) : secondQuantization (blockUnitary U V) (modeUnionTensorIsometry (occupationKet a ⊗ₜ[ℂ] occupationKet b)) = modeUnionTensorIsometry (secondQuantization U (occupationKet a) ⊗ₜ[ℂ] secondQuantization V (occupationKet b))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/TensorAction.lean#L60-L75

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction
import Definitions.hex_1d.hex_bb.Def_CVQKD_Purification_TensorAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution MvPolynomial Matrix
variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

theorem CVQKD.Purification.secondQuantization_block_kets (U : Matrix.unitaryGroup M ℂ)
    (V : Matrix.unitaryGroup N ℂ) (a : Occupation M) (b : Occupation N) :
    secondQuantization (blockUnitary U V)
      (modeUnionTensorIsometry (occupationKet a ⊗ₜ[ℂ] occupationKet b)) =
        modeUnionTensorIsometry
          (secondQuantization U (occupationKet a) ⊗ₜ[ℂ] secondQuantization V (occupationKet b)) := by sorry
