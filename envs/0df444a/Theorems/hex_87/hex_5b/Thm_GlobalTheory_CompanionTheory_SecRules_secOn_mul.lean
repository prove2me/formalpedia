-- Prove2me | Theorems.hex_87.hex_5b.Thm_GlobalTheory_CompanionTheory_SecRules_secOn_mul
-- name    : GlobalTheory.CompanionTheory.SecRules.secOn_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:24:51.130815+00:00
-- url     : https://prove2.me/theorems/875b0cda-ed85-59fa-9a0f-309e41127a75
-- title:
--   Sec Rules: sec On mul
-- statement:
--   The Sec Rules construction uses the sec On mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionOverIdempotentProperties.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionOverIdempotentProperties.lean#L16-L25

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

theorem GlobalTheory.CompanionTheory.SecRules.secOn_mul {S : Type} [CommRing S] {Y : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of S)}
    (e e' : S) (h : SecOn f e) : SecOn f (e * e') := by sorry
