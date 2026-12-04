-- Prove2me | Theorems.hex_66.hex_1c.Thm_GlobalTheory_CompanionTheory_ContAcr_exists_of_lc
-- name    : GlobalTheory.CompanionTheory.ContAcr.exists_of_lc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:52:17.63651+00:00
-- url     : https://prove2.me/theorems/661c7e1d-9e05-53e7-b807-eb0c9b6e9fd5
-- title:
--   Cont Acr: exists of lc
-- statement:
--   The Cont Acr construction uses the exists of lc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousFunctionsPeriodRingSeparation.lean#L86-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousFunctionsPeriodRingSeparation.lean#L86-L105

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
variable {R B X : Type} [CommRing R] [CommRing B] [TopologicalSpace X]
variable {j : B →+* R} {ev : X → R →+* B} {E : Clopens X → R}

theorem GlobalTheory.CompanionTheory.ContAcr.exists_of_lc [CompactSpace X] (hcompl : ∀ V, E V + E Vᶜ = 1) (hj : ∀ z b, ev z (j b) = b)
    (h1 : ∀ z (V : Clopens X), z ∈ V → ev z (E V) = 1) (I : Ideal R) (f : X → B) (hf : IsLocallyConstant f)
    (hI : ∀ z, j (f z) ∈ I) : ∃ x ∈ I, ∀ z, ev z x = f z := by sorry
