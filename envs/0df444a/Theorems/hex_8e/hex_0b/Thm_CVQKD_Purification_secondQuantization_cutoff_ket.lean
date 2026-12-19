-- Prove2me | Theorems.hex_8e.hex_0b.Thm_CVQKD_Purification_secondQuantization_cutoff_ket
-- name    : CVQKD.Purification.secondQuantization_cutoff_ket
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:25.86255+00:00
-- url     : https://prove2.me/theorems/8e0b0977-8077-5f35-8988-7806db85e2ce
-- title:
--   second Quantization cutoff ket (Purification.CutoffAction)
-- statement:
--   In the `CVQKD.Purification.CutoffAction` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.secondQuantization_cutoff_ket`) establishes the formalized property **second Quantization cutoff ket** within the purification, Haar twirling, and completely positive map constructions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.secondQuantization_cutoff_ket` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.secondQuantization_cutoff_ket (U : Matrix.unitaryGroup M ℂ) (b : CutoffIndex M K) : secondQuantization U (occupationKet b.val) = ∑ a : CutoffIndex M K, cutoffUnitary M K U a b • occupationKet a.val`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/CutoffAction.lean#L111-L122

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant Matrix
variable (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)

theorem CVQKD.Purification.secondQuantization_cutoff_ket (U : Matrix.unitaryGroup M ℂ) (b : CutoffIndex M K) :
    secondQuantization U (occupationKet b.val) =
      ∑ a : CutoffIndex M K, cutoffUnitary M K U a b • occupationKet a.val := by sorry
