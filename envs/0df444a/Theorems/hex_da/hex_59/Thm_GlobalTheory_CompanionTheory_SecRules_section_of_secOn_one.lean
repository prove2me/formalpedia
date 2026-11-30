-- Prove2me | Theorems.hex_da.hex_59.Thm_GlobalTheory_CompanionTheory_SecRules_section_of_secOn_one
-- name    : GlobalTheory.CompanionTheory.SecRules.section_of_secOn_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:24:51.229812+00:00
-- url     : https://prove2.me/theorems/da59d387-4bb0-501f-9c9b-dc30fa28145d
-- title:
--   Sec Rules: section of sec On one
-- statement:
--   The Sec Rules construction uses the section of sec On one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionOverIdempotentProperties.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionOverIdempotentProperties.lean#L27-L39

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_dd.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionOverIdempotentProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecRules

theorem GlobalTheory.CompanionTheory.SecRules.section_of_secOn_one {S : Type} [CommRing S] {Y : Scheme.{0}}
    {f : Y ⟶ Spec (CommRingCat.of S)} (h : SecOn f 1) :
    ∃ s : Spec (CommRingCat.of S) ⟶ Y, s ≫ f = 𝟙 _ := by sorry
