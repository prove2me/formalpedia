-- Prove2me | Theorems.hex_62.hex_90.Thm_GlobalTheory_T_limit_lists
-- name    : GlobalTheory.T.limit_lists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:24:42.188233+00:00
-- url     : https://prove2.me/theorems/6290c20c-8a2f-5a23-908f-d8121e62030e
-- title:
--   T: limit lists
-- statement:
--   The T construction uses the limit lists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitListsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitListsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e1.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitLists
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_ae.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitListsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.EGlue
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.limit_lists : GlobalTheory.CompanionTheory.EGlue.ConvStrip → GlobalTheory.CompanionTheory.EGlue.ConvShift → GlobalTheory.CompanionTheory.EGlue.ConvComp → GlobalTheory.CompanionTheory.EGlue.LimLists := by sorry
