-- Prove2me | Theorems.hex_af.hex_cc.Thm_GlobalTheory_MixedPlane_dbl_form
-- name    : GlobalTheory.MixedPlane.dbl_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:12:38.579554+00:00
-- url     : https://prove2.me/theorems/afcc115f-3837-501a-9874-4ceeee0bce5a
-- title:
--   Mixed Plane: dbl form
-- statement:
--   The Mixed Plane construction uses the dbl form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L71-L77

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

theorem GlobalTheory.MixedPlane.dbl_form (c : R →+* R) (J : Matrix (Fin n) (Fin n) R) (v₁ v₂ w₁ w₂ : Fin n → R) :
    Sum.elim v₁ v₂ ⬝ᵥ dbl J *ᵥ (fun r => c (Sum.elim w₁ w₂ r)) =
      v₁ ⬝ᵥ J *ᵥ (fun i => c (w₁ i)) - v₂ ⬝ᵥ J *ᵥ (fun i => c (w₂ i)) := by sorry
