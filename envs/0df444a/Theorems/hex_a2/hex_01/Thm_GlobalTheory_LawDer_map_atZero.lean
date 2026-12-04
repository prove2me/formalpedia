-- Prove2me | Theorems.hex_a2.hex_01.Thm_GlobalTheory_LawDer_map_atZero
-- name    : GlobalTheory.LawDer.map_atZero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:31:20.740213+00:00
-- url     : https://prove2.me/theorems/a201a3a8-5a03-5f92-98bf-ce6846da5bd7
-- title:
--   Law Der: map at Zero
-- statement:
--   The Law Der construction uses the map at Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapInvariantDerivationFormalGroupLawIterate.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapInvariantDerivationFormalGroupLawIterate.lean#L16-L22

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

theorem GlobalTheory.LawDer.map_atZero {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ}
    (H : MvPowerSeries (Fin d ⊕ Fin d) R) : map f (atZero H) = atZero (map f H) := by sorry
