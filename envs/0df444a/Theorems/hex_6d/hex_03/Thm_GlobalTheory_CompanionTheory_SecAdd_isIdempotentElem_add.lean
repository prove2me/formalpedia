-- Prove2me | Theorems.hex_6d.hex_03.Thm_GlobalTheory_CompanionTheory_SecAdd_isIdempotentElem_add
-- name    : GlobalTheory.CompanionTheory.SecAdd.isIdempotentElem_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:24:33.494429+00:00
-- url     : https://prove2.me/theorems/6d03be5b-1701-5dc0-9192-5f273f6f6da3
-- title:
--   Sec Add: is Idempotent Elem add
-- statement:
--   The Sec Add construction uses the is Idempotent Elem add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionOrthogonalIdempotentSum.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionOrthogonalIdempotentSum.lean#L44-L48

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

theorem GlobalTheory.CompanionTheory.SecAdd.isIdempotentElem_add {e e' : S} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (h : e * e' = 0) : IsIdempotentElem (e + e') := by sorry
