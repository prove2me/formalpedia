-- Prove2me | Theorems.hex_97.hex_d8.Thm_GlobalTheory_T_spec_pi_cofan_isColimit_of_ringEquiv
-- name    : GlobalTheory.T.spec_pi_cofan_isColimit_of_ringEquiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:27:46.750598+00:00
-- url     : https://prove2.me/theorems/97d8d63c-7290-5eb4-985d-bbaa5872e6f3
-- title:
--   T: spec pi cofan is Colimit of ring Equiv
-- statement:
--   The T construction uses the spec pi cofan is Colimit of ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecPiCofanIsColimitOfRingEquivStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecPiCofanIsColimitOfRingEquivStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecPiCofanIsColimitOfRingEquiv
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c6.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecPiCofanIsColimitOfRingEquivStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.spec_pi_cofan_isColimit_of_ringEquiv : ∀ (ι : Type) [Finite ι] (T : ι → Type) [∀ i, CommRing (T i)] (B : Type) [CommRing B] (e : B ≃+* (∀ i, T i)), Nonempty (IsColimit (Cofan.mk (Spec (CommRingCat.of B)) (fun i ↦ Spec.map (CommRingCat.ofHom ((Pi.evalRingHom T i).comp e.toRingHom))))) := by sorry
