-- Prove2me | Theorems.hex_91.hex_09.Thm_GlobalTheory_CompanionTheory_IdemObj_teich_mul_eq_zero
-- name    : GlobalTheory.CompanionTheory.IdemObj.teich_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:57:04.442774+00:00
-- url     : https://prove2.me/theorems/910909d4-9dd4-5d6a-95f0-fa785d6f01e6
-- title:
--   Idem Obj: teich mul eq zero
-- statement:
--   The Idem Obj construction uses the teich mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationUniversal.lean#L117-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationUniversal.lean#L117-L134

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_10.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IdemObj
variable {R : Type} [CommRing R] {e : R}

theorem GlobalTheory.CompanionTheory.IdemObj.teich_mul_eq_zero {l : ℕ} [Fact l.Prime] (he : IsIdempotentElem e) (x : WittVector l R)
    (hx : WittVector.map (Ideal.Quotient.mk (Ideal.span {1 - e})) x = 0) :
    WittVector.teichmuller l e * x = 0 := by sorry
