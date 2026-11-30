-- Prove2me | Theorems.hex_d9.hex_b7.Thm_GlobalTheory_Henselisation_EtNbhd_maximalIdeal_B_eq_map
-- name    : GlobalTheory.Henselisation.EtNbhd.maximalIdeal_B_eq_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:44:43.537136+00:00
-- url     : https://prove2.me/theorems/d9b7068b-d968-59eb-b0b0-d644bde48f74
-- title:
--   Et Nbhd: maximal Ideal B eq map
-- statement:
--   The Et Nbhd construction uses the maximal Ideal B eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealPointedEtaleNeighbourhoodEqMap.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealPointedEtaleNeighbourhoodEqMap.lean#L21-L23

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealPointedEtaleNeighbourhoodEqMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
open GlobalTheory GlobalTheory.Henselisation GlobalTheory.Henselisation.EtNbhd

theorem GlobalTheory.Henselisation.EtNbhd.maximalIdeal_B_eq_map (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R) :
    maximalIdeal i.B = (maximalIdeal R).map (algebraMap R i.B) := by sorry
