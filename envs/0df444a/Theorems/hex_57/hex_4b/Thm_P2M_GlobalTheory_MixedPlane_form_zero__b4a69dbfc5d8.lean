-- Prove2me | Theorems.hex_57.hex_4b.Thm_P2M_GlobalTheory_MixedPlane_form_zero__b4a69dbfc5d8
-- name    : P2M_GlobalTheory_MixedPlane_form_zero__b4a69dbfc5d8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:45.041999+00:00
-- url     : https://prove2.me/theorems/574bb00e-78bb-5587-baad-8f9c2d00c1aa
-- title:
--   P2 M Global Theory Mixed Plane form zero  b4a69dbfc5d8: P2 M Global Theory Mixed Plane form zero  b4a69dbfc5d8
-- statement:
--   The P2 M Global Theory Mixed Plane form zero  b4a69dbfc5d8 construction uses the P2 M Global Theory Mixed Plane form zero  b4a69dbfc5d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L84-L87

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Definitions.hex_02.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixedPlane
open Matrix
variable {R : Type} [CommRing R] {n m : ℕ}

theorem P2M_GlobalTheory_MixedPlane_form_zero__b4a69dbfc5d8 (J : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    v ⬝ᵥ J *ᵥ (fun _ => (0 : R)) = 0 := by sorry

alias «GlobalTheory».«MixedPlane».«form_zero'» := P2M_GlobalTheory_MixedPlane_form_zero__b4a69dbfc5d8
