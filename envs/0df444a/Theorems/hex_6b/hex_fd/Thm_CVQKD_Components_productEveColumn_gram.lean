-- Prove2me | Theorems.hex_6b.hex_fd.Thm_CVQKD_Components_productEveColumn_gram
-- name    : CVQKD.Components.productEveColumn_gram
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:24.295189+00:00
-- url     : https://prove2.me/theorems/6bfd0c7b-adbf-52a0-9d93-c9696bb4bef6
-- title:
--   product Eve Column gram (Components.FiniteColumnProducts)
-- statement:
--   In the `CVQKD.Components.FiniteColumnProducts` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.productEveColumn_gram`) establishes the formalized property **product Eve Column gram** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Finite products of actual one-copy column series. Positive count integrals provide genuine trace-norm convergence without trace-class completeness.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.productEveColumn_gram` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.productEveColumn_gram (n : ℕ) (v : Fin n → J → CanonicalCopy 1) (p : Fin n → J → ℝ) (hg : ∀ i j k, inner ℂ (v i j) (v i k) = if j = k then (p i j : ℂ) else 0) (j k : Fin n → J) : inner ℂ (productEveColumn n v j) (productEveColumn n v k) = if j = k then ((∏ i, p i (j i) : ℝ) : ℂ) else 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteColumnProducts.lean#L102-L118

import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

noncomputable section
/-! Finite products of actual one-copy column series. Positive count integrals
provide genuine trace-norm convergence without trace-class completeness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {J : Type*} [Countable J]
open scoped CVQKD.Components.LocalInst_CVQKD_Components_FiniteColumnProducts
omit [Countable J]

theorem CVQKD.Components.productEveColumn_gram (n : ℕ) (v : Fin n → J → CanonicalCopy 1)
    (p : Fin n → J → ℝ)
    (hg : ∀ i j k, inner ℂ (v i j) (v i k) = if j = k then (p i j : ℂ) else 0)
    (j k : Fin n → J) :
    inner ℂ (productEveColumn n v j) (productEveColumn n v k) =
      if j = k then ((∏ i, p i (j i) : ℝ) : ℂ) else 0 := by sorry
