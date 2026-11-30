-- Prove2me | Theorems.hex_ac.hex_61.Thm_P2M_GlobalTheory_EtC_secMap_res__566791485727
-- name    : P2M_GlobalTheory_EtC_secMap_res__566791485727
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:58:32.11114+00:00
-- url     : https://prove2.me/theorems/ac6123c9-8afa-41a3-887e-c1d5ef9b8b48
-- title:
--   P2 M Global Theory Et C sec Map res  566791485727: P2 M Global Theory Et C sec Map res  566791485727
-- statement:
--   The P2 M Global Theory Et C sec Map res  566791485727 construction uses the P2 M Global Theory Et C sec Map res  566791485727 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendScalarsTateTwistResolutionHomExtAugmentati.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendScalarsTateTwistResolutionHomExtAugmentati.lean#L14-L16

import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_52.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsTateTwistResolutionHomExtAugmentati
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
variable {R S : Type} [CommRing R] [CommRing S]

theorem P2M_GlobalTheory_EtC_secMap_res__566791485727 {F G : Shv R} (f : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) :
    Sec.res g (Sec.map f x) = Sec.map f (Sec.res g x) := by sorry

alias «GlobalTheory».«EtC».«secMap_res'» := P2M_GlobalTheory_EtC_secMap_res__566791485727
