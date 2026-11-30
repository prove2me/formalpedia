-- Prove2me | Theorems.hex_db.hex_02.Thm_P2M_GlobalTheory_Diag_PG_NodeParameters_logx_le__7365355f0ced
-- name    : P2M_GlobalTheory_Diag_PG_NodeParameters_logx_le__7365355f0ced
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:14.362562+00:00
-- url     : https://prove2.me/theorems/db028793-47a1-5c71-98e8-9fb54fefc869
-- title:
--   P2 M Global Theory Diag PG Node Parameters logx le  7365355f0ced: P2 M Global Theory Diag PG Node Parameters logx le  7365355f0ced
-- statement:
--   The P2 M Global Theory Diag PG Node Parameters logx le  7365355f0ced construction uses the P2 M Global Theory Diag PG Node Parameters logx le  7365355f0ced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NodesOfSizeData.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NodesOfSizeData.lean#L21-L24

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

theorem P2M_GlobalTheory_Diag_PG_NodeParameters_logx_le__7365355f0ced {eps x : ℝ} (he : 0 < eps) (hx : 0 ≤ x) : Real.log x ≤ 3 * x ^ (eps / 3) / eps := by sorry

alias «GlobalTheory».«Diag».«PG».«NodeParameters».«logx_le'» := P2M_GlobalTheory_Diag_PG_NodeParameters_logx_le__7365355f0ced
