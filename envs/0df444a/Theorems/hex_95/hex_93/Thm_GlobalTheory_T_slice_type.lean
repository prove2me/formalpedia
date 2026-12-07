-- Prove2me | Theorems.hex_95.hex_93.Thm_GlobalTheory_T_slice_type
-- name    : GlobalTheory.T.slice_type
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:34:23.60005+00:00
-- url     : https://prove2.me/theorems/95935911-0cab-5d1c-b2ae-d84fa6e7b748
-- title:
--   T: slice type
-- statement:
--   The T construction uses the slice type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SliceTypeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SliceTypeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bc.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceType
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_56.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceTypeStatement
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

theorem GlobalTheory.T.slice_type : GlobalTheory.CompanionTheory.EGlue.SliceType := by sorry
