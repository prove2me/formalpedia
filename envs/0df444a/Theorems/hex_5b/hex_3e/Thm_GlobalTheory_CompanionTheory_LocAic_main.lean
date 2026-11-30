-- Prove2me | Theorems.hex_5b.hex_3e.Thm_GlobalTheory_CompanionTheory_LocAic_main
-- name    : GlobalTheory.CompanionTheory.LocAic.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:42.143516+00:00
-- url     : https://prove2.me/theorems/5b3e4372-8921-556c-b2b2-9fa849fb3022
-- title:
--   Loc Aic: main
-- statement:
--   The Loc Aic construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalizationPreservesClosedness.lean#L89-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalizationPreservesClosedness.lean#L89-L96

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

theorem GlobalTheory.CompanionTheory.LocAic.main : ∀ {S : Type} [CommRing S] (ϖ : S),
    (Val ϖ → Loc S ∧ Loc (Localization.Away ϖ)) ∧ (Aic S → Aic (Localization.Away ϖ)) := by sorry
