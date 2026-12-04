-- Prove2me | Theorems.hex_7d.hex_74.Thm_GlobalTheory_CompanionTheory_Dblock_rightId
-- name    : GlobalTheory.CompanionTheory.Dblock.rightId
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:04:24.786805+00:00
-- url     : https://prove2.me/theorems/7d74dd9d-4c66-5f23-928f-769acb5785b0
-- title:
--   Dblock: right Id
-- statement:
--   The Dblock construction uses the right Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightIdentityStatement.lean#L8-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightIdentityStatement.lean#L8-L55

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_8a.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Rsw GlobalTheory.Cont
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock

theorem GlobalTheory.CompanionTheory.Dblock.rightId : RightId := by sorry
