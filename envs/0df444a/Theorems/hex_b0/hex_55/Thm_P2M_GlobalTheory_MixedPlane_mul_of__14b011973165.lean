-- Prove2me | Theorems.hex_b0.hex_55.Thm_P2M_GlobalTheory_MixedPlane_mul_of__14b011973165
-- name    : P2M_GlobalTheory_MixedPlane_mul_of__14b011973165
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:17:36.914689+00:00
-- url     : https://prove2.me/theorems/b055f20a-8f66-52e5-bac6-d27e6bfd5a60
-- title:
--   P2 M Global Theory Mixed Plane mul of  14b011973165: P2 M Global Theory Mixed Plane mul of  14b011973165
-- statement:
--   The P2 M Global Theory Mixed Plane mul of  14b011973165 construction uses the P2 M Global Theory Mixed Plane mul of  14b011973165 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L203-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L203-L205

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Definitions.hex_02.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairReal
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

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
variable {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {x y : Fin n → R} {ι : Matrix (Fin n) (Fin m) R}

theorem P2M_GlobalTheory_MixedPlane_mul_of__14b011973165 {N κ : Type} [Fintype N] (M : Matrix N N R) (f : κ → N → R) :
    M * Matrix.of (fun r k => f k r) = Matrix.of fun r k => (M *ᵥ f k) r := by sorry

alias «GlobalTheory».«MixedPlane».«mul_of'» := P2M_GlobalTheory_MixedPlane_mul_of__14b011973165
