-- Prove2me | Theorems.hex_91.hex_42.Thm_Formalism_FourierDecayAlt_P_theorem_P_module_compact_support
-- name    : Formalism.FourierDecayAlt.P.theorem_P_module_compact_support
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:56:41.969988+00:00
-- url     : https://prove2.me/theorems/91423f35-1e1f-5a99-b431-c327bc73d949
-- title:
--   P: theorem P module compact support
-- statement:
--   The P construction uses the theorem P module compact support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityCompactSupport.lean#L236-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityCompactSupport.lean#L236-L277

import Definitions.hex_7e.hex_2b.Def_Formalism_HermitianCurvature_StatementJCCpt
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_95.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt
open scoped ComplexOrder

theorem Formalism.FourierDecayAlt.P.theorem_P_module_compact_support : Formalism.FourierDecayAlt.JC.ThmPModuleOfActualCpt := by sorry
