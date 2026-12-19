-- Prove2me | Theorems.hex_73.hex_f4.Thm_CVQKD_Discrete_inner_inverseKet
-- name    : CVQKD.Discrete.inner_inverseKet
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:37.805555+00:00
-- url     : https://prove2.me/theorems/73f47bba-42c9-5104-bc27-861818dd200b
-- title:
--   inner inverse Ket (Discrete.InverseColumns)
-- statement:
--   In the `CVQKD.Discrete.InverseColumns` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.inner_inverseKet`) establishes the following result: The sum stops at the smaller of the two occupation indices, even if the chosen finite embedding is larger.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.inner_inverseKet` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.inner_inverseKet {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) {m : ℕ} (i j : Fin m) : inner ℂ (oneModeBasis i.val) (inverseKet d w g j.val) = (Real.exp g : ℂ) * ∑ k : Fin m, factorEntry d w i.val k.val * conj (factorEntry d w j.val k.val)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/InverseColumns.lean#L79-L92

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_14.hex_6f.Def_CVQKD_Discrete_InverseColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
/-! Explicit inversion on every number ket. No inverse on the whole Hilbert
space is used. Each column is a finite sum of vectors with infinite tails. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem CVQKD.Discrete.inner_inverseKet {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) {m : ℕ} (i j : Fin m) :
    inner ℂ (oneModeBasis i.val) (inverseKet d w g j.val) =
      (Real.exp g : ℂ) * ∑ k : Fin m, factorEntry d w i.val k.val *
        conj (factorEntry d w j.val k.val) := by sorry
