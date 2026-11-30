-- Prove2me | Theorems.hex_68.hex_d9.Thm_GlobalTheory_KZ_Transport_mapF_symm_mapF
-- name    : GlobalTheory.KZ.Transport.mapF_symm_mapF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:41:43.826772+00:00
-- url     : https://prove2.me/theorems/68d9af5b-b7cb-4d0b-9f9e-960739c4098d
-- title:
--   Transport: map F symm map F
-- statement:
--   The Transport construction uses the map F symm map F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleHeckePolyTransportRingEquiv.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleHeckePolyTransportRingEquiv.lean#L88-L92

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

theorem GlobalTheory.KZ.Transport.mapF_symm_mapF (ι : R ≃+* S) (F : ℂ → MvPolynomial (Fin 2) R) :
    mapF (ι.symm : S →+* R) (mapF (ι : R →+* S) F) = F := by sorry
