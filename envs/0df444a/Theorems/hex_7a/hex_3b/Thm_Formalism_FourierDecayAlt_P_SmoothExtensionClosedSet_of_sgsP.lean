-- Prove2me | Theorems.hex_7a.hex_3b.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_of_sgsP
-- name    : Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.of_sgsP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:00:17.131062+00:00
-- url     : https://prove2.me/theorems/7a3b059b-0b03-5f3d-a13e-78393967cfa3
-- title:
--   Smooth Extension Closed Set: of sgs P
-- statement:
--   The Smooth Extension Closed Set construction uses the of sgs P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L39-L42

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Set Filter Topology Metric PI.PolynomialProperness
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.of_sgsP {p : B.SS k r} (h1 : Matrix.of p.1.1 ∈ B.GV k r) (h2 : Matrix.of p.1.2 ∈ B.GV k r) (g : Mt k r) :
    Matrix.of (sgsP p g) = B.sgs p (Matrix.of g) := by sorry
