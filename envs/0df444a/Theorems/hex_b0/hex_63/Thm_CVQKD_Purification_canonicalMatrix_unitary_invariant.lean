-- Prove2me | Theorems.hex_b0.hex_63.Thm_CVQKD_Purification_canonicalMatrix_unitary_invariant
-- name    : CVQKD.Purification.canonicalMatrix_unitary_invariant
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:00.782438+00:00
-- url     : https://prove2.me/theorems/b0637a71-e123-5058-ad28-db83e463bdb2
-- title:
--   canonical Matrix unitary invariant (Purification.Vectorization)
-- statement:
--   In the `CVQKD.Purification.Vectorization` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.canonicalMatrix_unitary_invariant`) establishes the formalized property **canonical Matrix unitary invariant** within the purification, Haar twirling, and completely positive map constructions framework.
--
--   Module context: Literal occupation-basis vectorization. These finite algebraic identities do not identify a mixed invariant state with an invariant vector.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.canonicalMatrix_unitary_invariant` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.canonicalMatrix_unitary_invariant {r : Matrix I I ℂ} (hr : r.PosSemidef) (W : Matrix.unitaryGroup I ℂ) (hW : W.val * r * W.valᴴ = r) : W.val * canonicalMatrix r * W.valᴴ = canonicalMatrix r`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/Vectorization.lean#L96-L112

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization

noncomputable section
/-! Literal occupation-basis vectorization. These finite algebraic identities
do not identify a mixed invariant state with an invariant vector. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open CVQKD
open CVQKD.Purification
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem CVQKD.Purification.canonicalMatrix_unitary_invariant {r : Matrix I I ℂ} (hr : r.PosSemidef)
    (W : Matrix.unitaryGroup I ℂ) (hW : W.val * r * W.valᴴ = r) :
    W.val * canonicalMatrix r * W.valᴴ = canonicalMatrix r := by sorry
