-- Prove2me | Theorems.hex_ab.hex_a4.Thm_GlobalTheory_CompanionTheory_LocAic_aic_away
-- name    : GlobalTheory.CompanionTheory.LocAic.aic_away
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:24:36.012995+00:00
-- url     : https://prove2.me/theorems/aba4b4ef-37e2-5030-90ea-45ff2882b4a4
-- title:
--   Loc Aic: aic away
-- statement:
--   The Loc Aic construction uses the aic away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalizationPreservesClosedness.lean#L63-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalizationPreservesClosedness.lean#L63-L87

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_9f.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalizationPreservesClosedness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocAic
open Polynomial

theorem GlobalTheory.CompanionTheory.LocAic.aic_away {S : Type} [CommRing S] (π : S) (hA : Aic S) : Aic (Localization.Away π) := by sorry
