-- Prove2me | Theorems.hex_4f.hex_77.Thm_GlobalTheory_CompanionTheory_IdemObj_mul_mapAcr_eq_zero
-- name    : GlobalTheory.CompanionTheory.IdemObj.mul_mapAcr_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:56:56.623991+00:00
-- url     : https://prove2.me/theorems/4f7797b6-dd0c-57c4-bb81-443f993d7b49
-- title:
--   Idem Obj: mul map Acr eq zero
-- statement:
--   The Idem Obj construction uses the mul map Acr eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationUniversal.lean#L217-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationUniversal.lean#L217-L243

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
variable {l : ℕ} [Fact l.Prime]
variable {A B : PAlg l}

theorem GlobalTheory.CompanionTheory.IdemObj.mul_mapAcr_eq_zero (f : A ⟶ B) (hs : Function.Surjective (Hom.f f)) (E : A.W)
    (hE : ∀ w : A.W, WittVector.map (Hom.f f) w = 0 → E * w = 0) (n : ℕ) (x : A.Acr n)
    (hx : mapAcr f n x = 0) : A.toAcr n E * x = 0 := by sorry
