-- Prove2me | Theorems.hex_64.hex_f8.Thm_GlobalTheory_CompanionTheory_ValQuot_valuation_comparable_quotient
-- name    : GlobalTheory.CompanionTheory.ValQuot.valuation_comparable_quotient
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:10.939704+00:00
-- url     : https://prove2.me/theorems/64f8425f-7b4a-5636-bd45-f7b0db715dc0
-- title:
--   Val Quot: valuation comparable quotient
-- statement:
--   The Val Quot construction uses the valuation comparable quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComparableQuotientOfValuation.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComparableQuotientOfValuation.lean#L8-L44

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_31.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComparableQuotientOfValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ValQuot

theorem GlobalTheory.CompanionTheory.ValQuot.valuation_comparable_quotient : ∀ {S : Type} [CommRing S] (π : S), Val π → Val0 (S ⧸ Ideal.span {π}) := by sorry
