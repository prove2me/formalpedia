-- Prove2me | Theorems.hex_63.hex_92.Thm_GlobalTheory_CompanionTheory_SecAdd_secOn_add
-- name    : GlobalTheory.CompanionTheory.SecAdd.secOn_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:52.526997+00:00
-- url     : https://prove2.me/theorems/63923e7a-3c0e-51f3-8c0d-612003e3a9ca
-- title:
--   Sec Add: sec On add
-- statement:
--   The Sec Add construction uses the sec On add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionOrthogonalIdempotentSum.lean#L86-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionOrthogonalIdempotentSum.lean#L86-L109

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_5c.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionOrthogonalIdempotentSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open CategoryTheory.Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecAdd
variable {S : Type} [CommRing S]

theorem GlobalTheory.CompanionTheory.SecAdd.secOn_add : ∀ {S : Type} [CommRing S] (Y : Scheme.{0})
    (f : Y ⟶ Spec (CommRingCat.of S)) (e e' : S), IsIdempotentElem e → IsIdempotentElem e' →
    e * e' = 0 → SecOn f e → SecOn f e' → SecOn f (e + e') := by sorry
