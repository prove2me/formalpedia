-- Prove2me | Theorems.hex_ce.hex_cf.Thm_P2M_GlobalTheory_KZ_Transport_map_smul__9073f81bc507
-- name    : P2M_GlobalTheory_KZ_Transport_map_smul__9073f81bc507
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:38:46.442302+00:00
-- url     : https://prove2.me/theorems/cecfa709-e1e1-45d4-8418-61d1f279f225
-- title:
--   P2 M Global Theory KZ Transport map smul  9073f81bc507: P2 M Global Theory KZ Transport map smul  9073f81bc507
-- statement:
--   The P2 M Global Theory KZ Transport map smul  9073f81bc507 construction uses the P2 M Global Theory KZ Transport map smul  9073f81bc507 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleHeckePolyTransportRingEquiv.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleHeckePolyTransportRingEquiv.lean#L16-L18

import Mathlib
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimpleHeckePolyTransportRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.Transport
variable {R S : Type} [CommRing R] [CommRing S]

theorem P2M_GlobalTheory_KZ_Transport_map_smul__9073f81bc507 (φ : R →+* S) (c : R) (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.map φ (c • p) = φ c • MvPolynomial.map φ p := by sorry

alias «GlobalTheory».«KZ».«Transport».«map_smul'» := P2M_GlobalTheory_KZ_Transport_map_smul__9073f81bc507
