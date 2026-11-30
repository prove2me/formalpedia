-- Prove2me | Theorems.hex_6f.hex_2c.Thm_GlobalTheory_CompanionTheory_ChainSum_sdot_measurable
-- name    : GlobalTheory.CompanionTheory.ChainSum.sdot_measurable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:53:05.860425+00:00
-- url     : https://prove2.me/theorems/6f2c7770-3029-50e4-b6fc-9bf5bc06b48e
-- title:
--   Chain Sum: sdot measurable
-- statement:
--   The Chain Sum construction uses the sdot measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightTranslation.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightTranslation.lean#L8-L10

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_e3.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChainSum

theorem GlobalTheory.CompanionTheory.ChainSum.sdot_measurable {m : ℕ} (e : Fin m → SignType) : Measurable (sdot e) := by sorry
