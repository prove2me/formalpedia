-- Prove2me | Theorems.hex_7b.hex_5a.Thm_GlobalTheory_CompanionTheory_HaarUJ_haar_rinv_UJ
-- name    : GlobalTheory.CompanionTheory.HaarUJ.haar_rinv_UJ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:51:03.45215+00:00
-- url     : https://prove2.me/theorems/7b5a04d5-8836-5a2f-aed1-f7415f42c9ff
-- title:
--   Haar UJ: haar rinv UJ
-- statement:
--   The Haar UJ construction uses the haar rinv UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarRinvUJ.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarRinvUJ.lean#L9-L16

import Mathlib
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_8b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRinvUJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HaarUJ

theorem GlobalTheory.CompanionTheory.HaarUJ.haar_rinv_UJ : ∀ (n : ℕ) (ε : Fin n → Bool) (μ : Measure (Formalism.REAL.UJ ε)) [μ.IsHaarMeasure],
    μ.IsMulRightInvariant := by sorry
