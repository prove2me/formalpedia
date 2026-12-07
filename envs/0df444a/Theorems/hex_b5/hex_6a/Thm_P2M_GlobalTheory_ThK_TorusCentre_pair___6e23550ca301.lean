-- Prove2me | Theorems.hex_b5.hex_6a.Thm_P2M_GlobalTheory_ThK_TorusCentre_pair___6e23550ca301
-- name    : P2M_GlobalTheory_ThK_TorusCentre_pair___6e23550ca301
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:11:43.550155+00:00
-- url     : https://prove2.me/theorems/b56ad6e3-262d-5a76-af39-e301dd6bd5f9
-- title:
--   P2 M Global Theory Th K Torus Centre pair   6e23550ca301: P2 M Global Theory Th K Torus Centre pair   6e23550ca301
-- statement:
--   The P2 M Global Theory Th K Torus Centre pair   6e23550ca301 construction uses the P2 M Global Theory Th K Torus Centre pair   6e23550ca301 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L110-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L110-L116

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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

theorem P2M_GlobalTheory_ThK_TorusCentre_pair___6e23550ca301 (h1 : Iᵀ * J * I.map c = J₁) (h4x : X ᵥ* (J * I.map c) = 0) (h4y : Y ᵥ* (J * I.map c) = 0)
    (u : Fin d₁ → R) (a b : R) (u' : Fin d₁ → R) :
    (I *ᵥ u + a • X + b • Y) ⬝ᵥ J *ᵥ (fun i => c ((I *ᵥ u') i)) = (u ᵥ* J₁) ⬝ᵥ fun i => c (u' i) := by sorry

alias «GlobalTheory».«ThK».«TorusCentre».«pair_ι» := P2M_GlobalTheory_ThK_TorusCentre_pair___6e23550ca301
