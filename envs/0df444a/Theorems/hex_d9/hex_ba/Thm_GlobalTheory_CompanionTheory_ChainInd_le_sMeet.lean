-- Prove2me | Theorems.hex_d9.hex_ba.Thm_GlobalTheory_CompanionTheory_ChainInd_le_sMeet
-- name    : GlobalTheory.CompanionTheory.ChainInd.le_sMeet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:52:55.416132+00:00
-- url     : https://prove2.me/theorems/d9ba6da4-f26a-54e4-8c8a-06ec17a46b9a
-- title:
--   Chain Ind: le s Meet
-- statement:
--   The Chain Ind construction uses the le s Meet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L193-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean#L193-L198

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

theorem GlobalTheory.CompanionTheory.ChainInd.le_sMeet (x e e' : Fin m → SignType) (h : SLe x e) (h' : SLe x e') : SLe x (sMeet e e') := by sorry
