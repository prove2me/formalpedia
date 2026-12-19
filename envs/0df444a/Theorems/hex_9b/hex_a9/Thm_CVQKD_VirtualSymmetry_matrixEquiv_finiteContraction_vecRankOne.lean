-- Prove2me | Theorems.hex_9b.hex_a9.Thm_CVQKD_VirtualSymmetry_matrixEquiv_finiteContraction_vecRankOne
-- name    : CVQKD.VirtualSymmetry.matrixEquiv_finiteContraction_vecRankOne
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:16.112328+00:00
-- url     : https://prove2.me/theorems/9ba999fc-81a9-5256-99d9-fed10273f415
-- title:
--   matrix Equiv finite Contraction vec Rank One (VirtualSymmetry.MeasuredFiniteBra)
-- statement:
--   In the `CVQKD.VirtualSymmetry.MeasuredFiniteBra` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.VirtualSymmetry.matrixEquiv_finiteContraction_vecRankOne`) establishes the following result: The contracted finite matrix is exactly the existing rank-one operator.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 9 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.matrixEquiv_finiteContraction_vecRankOne` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.VirtualSymmetry.matrixEquiv_finiteContraction_vecRankOne [DecidableEq I] (x : I → ℂ) (C : Matrix I I ℂ) : matrixEquiv (finiteContraction x (vecRankOne C)) = rankOneTC (contractedVector x C) (contractedVector x C)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/VirtualSymmetry/MeasuredFiniteBra.lean#L74-L83

import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_b9.hex_2d.Def_CVQKD_Purification_PhysicalOperators
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_2d.hex_c3.Def_CVQKD_VirtualSymmetry_MeasuredFiniteBra

noncomputable section
/-! Exact finite-coordinate contraction of the actual retained optical bra.
All coefficients are literal complex conjugates of the measured vector, and
the output Hilbert space may have arbitrary dimension and operator rank. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne ContinuousLinearMap
variable {I L E : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.VirtualSymmetry.matrixEquiv_finiteContraction_vecRankOne [DecidableEq I]
    (x : I → ℂ) (C : Matrix I I ℂ) :
    matrixEquiv (finiteContraction x (vecRankOne C)) =
      rankOneTC (contractedVector x C) (contractedVector x C) := by sorry
