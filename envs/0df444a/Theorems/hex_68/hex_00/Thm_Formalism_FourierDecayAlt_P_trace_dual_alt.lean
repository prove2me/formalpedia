-- Prove2me | Theorems.hex_68.hex_00.Thm_Formalism_FourierDecayAlt_P_trace_dual_alt
-- name    : Formalism.FourierDecayAlt.P.trace_dual_alt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:40:07.87412+00:00
-- url     : https://prove2.me/theorems/68004835-0c63-4286-96c4-89db47bb13b2
-- title:
--   P: trace dual alt
-- statement:
--   The P construction uses the trace dual alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DualCovolumeChangeOfVariables.lean#L389-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DualCovolumeChangeOfVariables.lean#L389-L389

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_9a.hex_f2.Def_Lemmata_FiberEquations_FiberEq
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J Module
open scoped ComplexConjugate nonZeroDivisors
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.trace_dual_alt : Formalism.FourierDecayAlt.J.TraceDual := by sorry
