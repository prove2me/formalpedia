-- Prove2me | Theorems.hex_5a.hex_49.Thm_GlobalTheory_CompanionTheory_ChainInd_sMeet_le_right
-- name    : GlobalTheory.CompanionTheory.ChainInd.sMeet_le_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:52:42.396129+00:00
-- url     : https://prove2.me/theorems/5a49bed8-72a5-5422-aad1-ba571f897e3f
-- title:
--   Chain Ind: s Meet le right
-- statement:
--   The Chain Ind construction uses the s Meet le right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L185-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L185-L191

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_f8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChainInd
variable {m : ℕ}

theorem GlobalTheory.CompanionTheory.ChainInd.sMeet_le_right (e e' : Fin m → SignType) : SLe (sMeet e e') e' := by sorry
