-- Prove2me | Theorems.hex_4a.hex_de.Thm_GlobalTheory_CompanionTheory_PerfectWittMaps_isAdicComplete_of_pow_eq_zero
-- name    : GlobalTheory.CompanionTheory.PerfectWittMaps.isAdicComplete_of_pow_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:24:59.081383+00:00
-- url     : https://prove2.me/theorems/4adefcad-8680-5e1e-a494-13e3bfb20082
-- title:
--   Perfect Witt Maps: is Adic Complete of pow eq zero
-- statement:
--   The Perfect Witt Maps construction uses the is Adic Complete of pow eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowEqZero.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowEqZero.lean#L9-L20

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_c4.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfPowEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectWittMaps

theorem GlobalTheory.CompanionTheory.PerfectWittMaps.isAdicComplete_of_pow_eq_zero (p : ℕ) {B : Type} [CommRing B] {n : ℕ} (hn : (p : B) ^ n = 0) :
    IsAdicComplete (Ideal.span {(p : B)}) B := by sorry
