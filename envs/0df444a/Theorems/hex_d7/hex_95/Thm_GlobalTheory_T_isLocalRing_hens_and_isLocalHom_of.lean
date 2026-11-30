-- Prove2me | Theorems.hex_d7.hex_95.Thm_GlobalTheory_T_isLocalRing_hens_and_isLocalHom_of
-- name    : GlobalTheory.T.isLocalRing_hens_and_isLocalHom_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:50:50.816583+00:00
-- url     : https://prove2.me/theorems/d795b237-28fb-57d3-a0ed-59a515cdcf77
-- title:
--   T: is Local Ring hens and is Local Hom of
-- statement:
--   The T construction uses the is Local Ring hens and is Local Hom of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HensIsLocalRingAndIsLocalHomOfStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HensIsLocalRingAndIsLocalHomOfStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HensIsLocalRingAndIsLocalHomOf
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HensIsLocalRingAndIsLocalHomOfStatement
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

theorem GlobalTheory.T.isLocalRing_hens_and_isLocalHom_of : ∀ (R : Type) [CommRing R] [IsLocalRing R], IsLocalRing (Hens R) ∧ ∀ i : EtNbhd R, IsLocalHom (Hens.of i) := by sorry
