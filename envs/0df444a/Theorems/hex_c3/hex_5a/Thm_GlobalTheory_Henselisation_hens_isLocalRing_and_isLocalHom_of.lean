-- Prove2me | Theorems.hex_c3.hex_5a.Thm_GlobalTheory_Henselisation_hens_isLocalRing_and_isLocalHom_of
-- name    : GlobalTheory.Henselisation.hens_isLocalRing_and_isLocalHom_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:48:45.319926+00:00
-- url     : https://prove2.me/theorems/c35a8fc5-654a-5c21-af52-72bb70155379
-- title:
--   Henselisation: hens is Local Ring and is Local Hom of
-- statement:
--   The Henselisation construction uses the hens is Local Ring and is Local Hom of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HensIsLocalRingAndIsLocalHomOf.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HensIsLocalRingAndIsLocalHomOf.lean#L74-L79

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_29.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirectedStatement
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingTransitionMapIsLocalHomInjectiStatement
import Definitions.hex_71.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNbhdTransitionMapDirectedSystemStatement
import Definitions.hex_1f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HensIsLocalRingAndIsLocalHomOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.Henselisation

theorem GlobalTheory.Henselisation.hens_isLocalRing_and_isLocalHom_of :
    ∀ (R : Type) [CommRing R] [IsLocalRing R], IsLocalRing (Hens R) ∧ ∀ i : EtNbhd R, IsLocalHom (Hens.of i) := by sorry
