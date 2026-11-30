-- Prove2me | Theorems.hex_d5.hex_e1.Thm_GlobalTheory_CompanionTheory_SecAdd_away_orth_eq_zero
-- name    : GlobalTheory.CompanionTheory.SecAdd.away_orth_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:24:47.826136+00:00
-- url     : https://prove2.me/theorems/d5e19c5b-e64c-5a0a-99b1-13e38782b861
-- title:
--   Sec Add: away orth eq zero
-- statement:
--   The Sec Add construction uses the away orth eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionOrthogonalIdempotentSum.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionOrthogonalIdempotentSum.lean#L19-L22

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

theorem GlobalTheory.CompanionTheory.SecAdd.away_orth_eq_zero {e x : S} (he : IsIdempotentElem e) (h : e * x = 0) :
    algebraMap S (Localization.Away e) x = 0 := by sorry
