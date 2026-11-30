-- Prove2me | Theorems.hex_7c.hex_70.Thm_GlobalTheory_CompanionTheory_LocAic_mem_of_compare
-- name    : GlobalTheory.CompanionTheory.LocAic.mem_of_compare
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:24:41.098066+00:00
-- url     : https://prove2.me/theorems/7c70485f-3b20-4270-8ca3-d6fbb275ac63
-- title:
--   Loc Aic: mem of compare
-- statement:
--   The Loc Aic construction uses the mem of compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalizationPreservesClosedness.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalizationPreservesClosedness.lean#L8-L17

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

theorem GlobalTheory.CompanionTheory.LocAic.mem_of_compare {A : Type} [CommRing A] {e f : A}
    (h1 : e * (1 - f) ∈ Ideal.span {f}) (h2 : (1 - e) * f ∈ Ideal.span {1 - f}) :
    e ∈ Ideal.span {f} ∧ 1 - e ∈ Ideal.span {1 - f} := by sorry
