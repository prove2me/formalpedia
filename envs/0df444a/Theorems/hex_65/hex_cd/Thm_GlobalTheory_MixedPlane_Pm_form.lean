-- Prove2me | Theorems.hex_65.hex_cd.Thm_GlobalTheory_MixedPlane_Pm_form
-- name    : GlobalTheory.MixedPlane.Pm_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:53:58.939895+00:00
-- url     : https://prove2.me/theorems/65cdd856-80e7-5481-9aa5-ac263923bf90
-- title:
--   Mixed Plane: Pm form
-- statement:
--   The Mixed Plane construction uses the Pm form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L167-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L167-L171

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Definitions.hex_02.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairReal
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl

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

theorem GlobalTheory.MixedPlane.Pm_form (c : R →+* R) (J : Matrix (Fin n) (Fin n) R) (x y v₁ v₂ : Fin n → R) :
    (fun j => Sum.elim v₁ v₂ ⬝ᵥ dbl J *ᵥ fun r => c (Pm x y r j)) =
      ![v₁ ⬝ᵥ J *ᵥ (fun i => c (x i)), v₁ ⬝ᵥ J *ᵥ (fun i => c (y i)), -(v₂ ⬝ᵥ J *ᵥ (fun i => c (x i))),
        -(v₂ ⬝ᵥ J *ᵥ (fun i => c (y i)))] := by sorry
