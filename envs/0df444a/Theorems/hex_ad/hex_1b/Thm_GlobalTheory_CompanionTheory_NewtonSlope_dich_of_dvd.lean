-- Prove2me | Theorems.hex_ad.hex_1b.Thm_GlobalTheory_CompanionTheory_NewtonSlope_dich_of_dvd
-- name    : GlobalTheory.CompanionTheory.NewtonSlope.dich_of_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:25:20.549117+00:00
-- url     : https://prove2.me/theorems/ad1b3727-6c2b-54ae-af9b-598cfb0dede9
-- title:
--   Newton Slope: dich of dvd
-- statement:
--   The Newton Slope construction uses the dich of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonPolygonSlopeExistence.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewtonPolygonSlopeExistence.lean#L39-L44

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_2f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonPolygonSlopeExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewtonSlope

theorem GlobalTheory.CompanionTheory.NewtonSlope.dich_of_dvd {S : Type} [CommRing S] {ϖ : S} (hD : Dich ϖ) {a b : S} {M : ℕ}
    (h : a ∣ ϖ ^ M) : b ∣ a ∨ a ∣ b := by sorry
