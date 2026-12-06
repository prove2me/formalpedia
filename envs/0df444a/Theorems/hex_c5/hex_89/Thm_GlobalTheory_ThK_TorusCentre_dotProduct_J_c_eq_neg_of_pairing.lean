-- Prove2me | Theorems.hex_c5.hex_89.Thm_GlobalTheory_ThK_TorusCentre_dotProduct_J_c_eq_neg_of_pairing
-- name    : GlobalTheory.ThK.TorusCentre.dotProduct_J_c_eq_neg_of_pairing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T23:09:23.598351+00:00
-- url     : https://prove2.me/theorems/c5890b5c-f380-521f-ac74-9e82ee1212f4
-- title:
--   Torus Centre: dot Product J c eq neg of pairing
-- statement:
--   The Torus Centre construction uses the dot Product J c eq neg of pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L98-L102

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TorusCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {R : Type} [CommRing R] (c : R →+* R) {d d₁ : ℕ} {J : Matrix (Fin d) (Fin d) R} {I : Matrix (Fin d) (Fin d₁) R}
  {J₁ : Matrix (Fin d₁) (Fin d₁) R} {X Y : Fin d → R}

theorem GlobalTheory.ThK.TorusCentre.dotProduct_J_c_eq_neg_of_pairing (h3x : Iᵀ *ᵥ (J *ᵥ fun i => c (X i)) = 0) (hxx : X ⬝ᵥ J *ᵥ (fun i => c (X i)) = 0)
    (hyx : Y ⬝ᵥ J *ᵥ (fun i => c (X i)) = -1) (u : Fin d₁ → R) (a b : R) :
    (I *ᵥ u + a • X + b • Y) ⬝ᵥ J *ᵥ (fun i => c (X i)) = -b := by sorry
