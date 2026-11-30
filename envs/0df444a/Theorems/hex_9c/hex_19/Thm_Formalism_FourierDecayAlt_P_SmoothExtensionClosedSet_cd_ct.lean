-- Prove2me | Theorems.hex_9c.hex_19.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_cd_ct
-- name    : Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.cd_ct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:59:57.590767+00:00
-- url     : https://prove2.me/theorems/9c19bb3d-1c95-5027-97dc-a9ec8314d5af
-- title:
--   Smooth Extension Closed Set: cd ct
-- statement:
--   The Smooth Extension Closed Set construction uses the cd ct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AutomorphicInSphericalLevel.lean#L55-L57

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
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}

theorem Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.cd_ct {f : X → Mt k r} (hf : ContDiff ℝ n f) : ContDiff ℝ n fun x => ct (f x) := by sorry
