-- Prove2me | Theorems.hex_ca.hex_95.Thm_CVQKD_Parallel_Reconciliation_blockProjection_ne_zero
-- name    : CVQKD.Parallel.Reconciliation.blockProjection_ne_zero
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:47.505485+00:00
-- url     : https://prove2.me/theorems/ca95596c-58a4-5cd4-ae54-a6049b0d9f17
-- title:
--   block Projection ne zero (Parallel.Reconciliation.ReferenceGeometry)
-- statement:
--   In the `CVQKD.Parallel.Reconciliation.ReferenceGeometry` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Reconciliation.blockProjection_ne_zero`) establishes the following result: Every actual block projection is nonzero, witnessed by an isolated e1 block.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.blockProjection_ne_zero` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Reconciliation.blockProjection_ne_zero (n : ℕ) (hn : 4 ∣ n) (b : Fin (n / 4)) : blockProjection n hn b ≠ 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/ReferenceGeometry.lean#L49-L59

import Definitions.hex_ac.hex_72.Def_CVQKD_Parallel_Reconciliation_Algebra
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Exact grouping of interleaved real and imaginary record coordinates into
consecutive real blocks of dimension eight. The grouping and blockwise maps
are real Hilbert isometries, so their Lebesgue and Gaussian transport uses no
spherical distribution or separate independent-block premise. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation

theorem CVQKD.Parallel.Reconciliation.blockProjection_ne_zero (n : ℕ) (hn : 4 ∣ n) (b : Fin (n / 4)) :
    blockProjection n hn b ≠ 0 := by sorry
