-- Prove2me | Theorems.hex_99.hex_15.Thm_P2M_GlobalTheory_Diag_PG_NodeParameters_w___eq_567bb07e0ccb
-- name    : P2M_GlobalTheory_Diag_PG_NodeParameters_w___eq_567bb07e0ccb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:16.266399+00:00
-- url     : https://prove2.me/theorems/9915fca6-951a-5808-b95f-fab191428a50
-- title:
--   P2 M Global Theory Diag PG Node Parameters w   eq 567bb07e0ccb: P2 M Global Theory Diag PG Node Parameters w   eq 567bb07e0ccb
-- statement:
--   The P2 M Global Theory Diag PG Node Parameters w   eq 567bb07e0ccb construction uses the P2 M Global Theory Diag PG Node Parameters w   eq 567bb07e0ccb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NodesOfSizeData.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NodesOfSizeData.lean#L72-L79

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NodesOfSizeData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Diag.PG
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.NodeParameters

theorem P2M_GlobalTheory_Diag_PG_NodeParameters_w___eq_567bb07e0ccb {D : D7} (L : SizeData₂ D) : L.sc.w'' D.R.n = L.sc.b / (L.sc.X' * D.R.n) := by sorry

alias «GlobalTheory».«Diag».«PG».«NodeParameters».«w''_eq» := P2M_GlobalTheory_Diag_PG_NodeParameters_w___eq_567bb07e0ccb
