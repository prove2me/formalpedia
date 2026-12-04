-- Prove2me | Theorems.hex_4b.hex_bf.Thm_GlobalTheory_LawDer_map_smul_coeffChange
-- name    : GlobalTheory.LawDer.map_smul_coeffChange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:28:21.52506+00:00
-- url     : https://prove2.me/theorems/4bbf8344-e66c-51e1-bd0f-4288ffbcd923
-- title:
--   Law Der: map smul coeff Change
-- statement:
--   The Law Der construction uses the map smul coeff Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapInvariantDerivationFormalGroupLawIterate.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapInvariantDerivationFormalGroupLawIterate.lean#L24-L27

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_74.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapInvariantDerivationFormalGroupLawIterate
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
open GlobalTheory GlobalTheory.LawDer

theorem GlobalTheory.LawDer.map_smul_coeffChange {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : R)
    (H : MvPowerSeries σ R) : map f (a • H) = f a • map f H := by sorry
