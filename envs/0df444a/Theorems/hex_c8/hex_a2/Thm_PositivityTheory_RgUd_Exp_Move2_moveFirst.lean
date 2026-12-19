-- Prove2me | Theorems.hex_c8.hex_a2.Thm_PositivityTheory_RgUd_Exp_Move2_moveFirst
-- name    : PositivityTheory.RgUd.Exp.Move2.moveFirst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:48:27.404637+00:00
-- url     : https://prove2.me/theorems/c8a2fbc8-0f1e-55b4-bcc4-bc8ec81a96a9
-- title:
--   Move2: move First
-- statement:
--   The Move2 construction uses the move First property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/FirstPairExistence/ExistsPairFirst.lean#L244-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/FirstPairExistence/ExistsPairFirst.lean#L244-L287

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_6c.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_FirstPairExistence_ExistsPairFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Move2
open PositivityTheory.RgUd.Exp
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1600000

theorem PositivityTheory.RgUd.Exp.Move2.moveFirst : FactorIrr k → Comm2Irr k → MoveFirst k := by sorry
