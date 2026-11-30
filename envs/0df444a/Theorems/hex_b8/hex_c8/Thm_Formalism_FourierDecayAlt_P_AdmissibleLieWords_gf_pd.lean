-- Prove2me | Theorems.hex_b8.hex_c8.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_gf_pd
-- name    : Formalism.FourierDecayAlt.P.AdmissibleLieWords.gf_pd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:26:21.547994+00:00
-- url     : https://prove2.me/theorems/b8c8efd0-03fa-45a3-b06a-b7354a6df993
-- title:
--   Admissible Lie Words: gf pd
-- statement:
--   The Admissible Lie Words construction uses the gf pd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DminStarPd.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DminStarPd.lean#L18-L20

import Definitions.hex_c4.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZinvBound
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_35.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_WeightBoundMultiplicative
import Definitions.hex_b5.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DminStarPd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexConjugate ContDiff Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.AdmissibleLieWords
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.AdmissibleLieWords.gf_pd (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) :
    U.IsPolyDeg (2 * r + 2) (fun g : Mat k r => ((Gf k r z z' g : ℝ) : ℂ)) := by sorry
