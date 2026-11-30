-- Prove2me | Theorems.hex_d3.hex_15.Thm_GlobalTheory_T_etaleNbhdLocalRingTransitionMap_isLocalHom_injective
-- name    : GlobalTheory.T.etaleNbhdLocalRingTransitionMap_isLocalHom_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:14.44319+00:00
-- url     : https://prove2.me/theorems/d31526f7-47b1-5d6a-bbf4-0a71d0c28f43
-- title:
--   T: etale Nbhd Local Ring Transition Map is Local Hom injective
-- statement:
--   The T construction uses the etale Nbhd Local Ring Transition Map is Local Hom injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNbhdLocalRingTransitionMapIsLocalHomInjectiStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNbhdLocalRingTransitionMapIsLocalHomInjectiStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingTransitionMapIsLocalHomInjecti
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingTransitionMapIsLocalHomInjectiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etaleNbhdLocalRingTransitionMap_isLocalHom_injective : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i j : EtNbhd R) (h : i ≤ j), IsLocalHom (EtNbhd.trans h) ∧ Function.Injective (EtNbhd.trans h) := by sorry
