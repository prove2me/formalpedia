-- Prove2me | Theorems.hex_b1.hex_39.Thm_GlobalTheory_T_flat_localRing_pointedEtaleNeighbourhood
-- name    : GlobalTheory.T.flat_localRing_pointedEtaleNeighbourhood
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:47:14.232129+00:00
-- url     : https://prove2.me/theorems/b13935a6-279d-5f35-aa82-1916c6e4ac5b
-- title:
--   T: flat local Ring pointed Etale Neighbourhood
-- statement:
--   The T construction uses the flat local Ring pointed Etale Neighbourhood property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatLocalRingPointedEtaleNeighbourhoodStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatLocalRingPointedEtaleNeighbourhoodStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalRingPointedEtaleNeighbourhood
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_8d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalRingPointedEtaleNeighbourhoodStatement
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

theorem GlobalTheory.T.flat_localRing_pointedEtaleNeighbourhood : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R), Module.Flat R i.B := by sorry
