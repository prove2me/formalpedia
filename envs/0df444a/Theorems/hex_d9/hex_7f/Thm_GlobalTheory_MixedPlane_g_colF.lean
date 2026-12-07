-- Prove2me | Theorems.hex_d9.hex_7f.Thm_GlobalTheory_MixedPlane_g_colF
-- name    : GlobalTheory.MixedPlane.g_colF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:50:06.05255+00:00
-- url     : https://prove2.me/theorems/d97f3322-9a3e-5198-948e-0366d97d00d1
-- title:
--   Mixed Plane: g col F
-- statement:
--   The Mixed Plane construction uses the g col F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L181-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L181-L201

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
variable {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {x y : Fin n → R} {ι : Matrix (Fin n) (Fin m) R}

theorem GlobalTheory.MixedPlane.g_colF (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j)
    (hXX : x ⬝ᵥ J *ᵥ (fun i => c (x i)) = 0) (hYY : y ⬝ᵥ J *ᵥ (fun i => c (y i)) = 0)
    (hXY : x ⬝ᵥ J *ᵥ (fun i => c (y i)) = 1)
    (hιx : ∀ j, (fun r => ι r j) ⬝ᵥ J *ᵥ (fun i => c (x i)) = 0)
    (hιy : ∀ j, (fun r => ι r j) ⬝ᵥ J *ᵥ (fun i => c (y i)) = 0) (h : R) (k : Fin m ⊕ Fin 2) :
    rankMat c (dbl J) (Pm x y) (Cm h) *ᵥ colF x ι k = Sum.elim (colS x y ι k) (colS x y ι k) := by sorry
