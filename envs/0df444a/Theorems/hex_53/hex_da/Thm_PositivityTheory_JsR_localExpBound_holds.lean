-- Prove2me | Theorems.hex_53.hex_da.Thm_PositivityTheory_JsR_localExpBound_holds
-- name    : PositivityTheory.JsR.localExpBound_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:45:05.486111+00:00
-- url     : https://prove2.me/theorems/53da41f3-0660-51ab-8c4c-20ccde632595
-- title:
--   Js R: local Exp Bound holds
-- statement:
--   The Js R construction uses the local Exp Bound holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/RamifiedExponentBounds/LocalExpBoundHolds.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/RamifiedExponentBounds/LocalExpBoundHolds.lean#L8-L12

import Definitions.hex_7e.hex_32.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_RamifiedExponentBounds_LocalSpreadOfLocalExpBound
import Definitions.hex_17.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_ExpBound
import Definitions.hex_bf.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_GenericUnitary_IsGenericOfEquiv
import Definitions.hex_55.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnitaryDualGLOfTwo
import Definitions.hex_b6.hex_79.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_RamifiedExponentBounds_LocalExpBoundHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.JsR

theorem PositivityTheory.JsR.localExpBound_holds : LocalExpBound := by sorry
