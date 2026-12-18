-- Prove2me | Theorems.hex_5d.hex_d0.Thm_GlobalTheory_FrobUnit_isUnit_of_isUnit_map
-- name    : GlobalTheory.FrobUnit.isUnit_of_isUnit_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T04:24:57.775506+00:00
-- url     : https://prove2.me/theorems/5dd05698-9299-5d3f-9373-88d4d4674475
-- title:
--   Frob Unit: is Unit of is Unit map
-- statement:
--   The Frob Unit construction uses the is Unit of is Unit map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusMatrixIsUnitAdaptedBasis.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusMatrixIsUnitAdaptedBasis.lean#L9-L27

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_92.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogFirstBlockSmallOfFrobeniusStatement
import Definitions.hex_b4.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallModMaximalOfFrobeniusImageSmallStatement
import Definitions.hex_d5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixIsUnitAdaptedBasis
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.FrobUnit

theorem GlobalTheory.FrobUnit.isUnit_of_isUnit_map {p : ℕ} {B O Q : Type} [CommRing B] [CommRing Q] [CommRing O]
    [Algebra B Q] {θ : B →+* O} (hF : IsFrame p Q θ) (b : B) (hb : IsUnit (θ b)) : IsUnit b := by sorry
