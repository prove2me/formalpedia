-- Prove2me | Theorems.hex_53.hex_78.Thm_GlobalTheory_CompanionTheory_PdTF_exists_dividedPowers
-- name    : GlobalTheory.CompanionTheory.PdTF.exists_dividedPowers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:18.121313+00:00
-- url     : https://prove2.me/theorems/5378ce19-6434-4ff6-80d5-2e0731434088
-- title:
--   Pd TF: exists divided Powers
-- statement:
--   The Pd TF construction uses the exists divided Powers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerStructureExists.lean#L14-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerStructureExists.lean#L14-L107

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_de.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerStructureExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PdTF

theorem GlobalTheory.CompanionTheory.PdTF.exists_dividedPowers {S : Type} [CommRing S] (hS : TF S) (I : Ideal S) (hI : PdI I) :
    ∃ δ : DividedPowers I, IsPd (RingHom.id S) I δ := by sorry
