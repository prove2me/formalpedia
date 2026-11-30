-- Prove2me | Theorems.hex_c8.hex_b8.Thm_Formalism_FourierDecayAlt_P_norm_eq_of_pow_eq_same
-- name    : Formalism.FourierDecayAlt.P.norm_eq_of_pow_eq_same
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:02:23.64821+00:00
-- url     : https://prove2.me/theorems/c8b894ee-e890-57a2-831f-9b15faca3a02
-- title:
--   P: norm eq of pow eq same
-- statement:
--   The P construction uses the norm eq of pow eq same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InnerAveragingInputOfSliceData.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InnerAveragingInputOfSliceData.lean#L19-L21

import Definitions.hex_9f.hex_6b.Def_Formalism_HermitianCurvature_OrbitalIntegralDiagonalSlice
import Definitions.hex_61.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChangeOfVariablesXy
import Definitions.hex_6f.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityLemmaOfReductions
import Definitions.hex_78.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdOfLargeConstant
import Definitions.hex_d0.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnitriangularEqOneOfMinorsNonzero
import Definitions.hex_f9.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InnerDensityOfAveraging
import Definitions.hex_85.hex_a2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AveragingVanishes
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_c9.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InnerAveragingInputOfSliceData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6 Formalism.FourierDecayAlt.DensityAveraging Formalism.FourierDecayAlt.OrbitalSlices

theorem Formalism.FourierDecayAlt.P.norm_eq_of_pow_eq_same {s : ℕ} (hs : 0 < s) {a z z₀ : ℂ} (hz : z ^ s = a) (hz₀ : z₀ ^ s = a) : ‖z‖ = ‖z₀‖ := by sorry
