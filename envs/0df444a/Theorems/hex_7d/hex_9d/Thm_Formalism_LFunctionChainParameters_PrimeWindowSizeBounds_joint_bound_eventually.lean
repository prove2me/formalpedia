-- Prove2me | Theorems.hex_7d.hex_9d.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_joint_bound_eventually
-- name    : Formalism.LFunctionChainParameters.PrimeWindowSizeBounds.joint_bound_eventually
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:34:53.345808+00:00
-- url     : https://prove2.me/theorems/7d9d88ee-8d7b-4859-b67d-b13121cc9dcc
-- title:
--   Prime Window Size Bounds: joint bound eventually
-- statement:
--   The Prime Window Size Bounds construction uses the joint bound eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/OneLeThresholdMulPowers.lean#L1146-L1153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/OneLeThresholdMulPowers.lean#L1146-L1153

import Definitions.hex_8c.hex_51.Def_Formalism_SizeWindowBrackets_WindowSettingSatisfiable
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
open Finset Classical
open Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.LErr

theorem Formalism.LFunctionChainParameters.PrimeWindowSizeBounds.joint_bound_eventually : WindowLossesEventual := by sorry
