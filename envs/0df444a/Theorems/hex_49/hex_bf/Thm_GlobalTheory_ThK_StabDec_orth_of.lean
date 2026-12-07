-- Prove2me | Theorems.hex_49.hex_bf.Thm_GlobalTheory_ThK_StabDec_orth_of
-- name    : GlobalTheory.ThK.StabDec.orth_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:43:15.735381+00:00
-- url     : https://prove2.me/theorems/49bf09e5-a604-5acc-be03-2d9794fca1ed
-- title:
--   Stab Dec: orth of
-- statement:
--   The Stab Dec construction uses the orth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanParabolicFixedDecomposition.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanParabolicFixedDecomposition.lean#L33-L37

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_22.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviLiftOfAdaptedPlane
import Definitions.hex_66.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSmallUnitary
import Definitions.hex_54.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanParabolicFixedDecomposition
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.StabDec
open Matrix
variable {R : Type} [CommRing R] (c : R →+* R) {d d₁ : ℕ} (Jd : Matrix (Fin d) (Fin d) R)
  (J₁ : Matrix (Fin d₁) (Fin d₁) R) (I : Matrix (Fin d) (Fin d₁) R) (P : Matrix (Fin d₁) (Fin d) R) (x y : Fin d → R)

theorem GlobalTheory.ThK.StabDec.orth_of (hc : Iᵀ * Jd = J₁ * P.map c) (hPx : P *ᵥ x = 0) :
    Iᵀ *ᵥ (Jd *ᵥ fun i => c (x i)) = 0 := by sorry
