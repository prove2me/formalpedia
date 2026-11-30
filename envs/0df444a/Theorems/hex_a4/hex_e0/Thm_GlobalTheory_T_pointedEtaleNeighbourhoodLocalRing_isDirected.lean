-- Prove2me | Theorems.hex_a4.hex_e0.Thm_GlobalTheory_T_pointedEtaleNeighbourhoodLocalRing_isDirected
-- name    : GlobalTheory.T.pointedEtaleNeighbourhoodLocalRing_isDirected
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:46:35.042328+00:00
-- url     : https://prove2.me/theorems/a4e08f5c-0e87-5be8-be60-cd3677d8f973
-- title:
--   T: pointed Etale Neighbourhood Local Ring is Directed
-- statement:
--   The T construction uses the pointed Etale Neighbourhood Local Ring is Directed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointedEtaleNeighbourhoodLocalRingIsDirectedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointedEtaleNeighbourhoodLocalRingIsDirectedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a6.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirected
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_29.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirectedStatement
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

theorem GlobalTheory.T.pointedEtaleNeighbourhoodLocalRing_isDirected : ∀ (R : Type) [CommRing R] [IsLocalRing R], IsDirected (EtNbhd R) (· ≤ ·) := by sorry
