-- Prove2me | Theorems.hex_8e.hex_18.Thm_GlobalTheory_KInfLevi_vecMul_fix
-- name    : GlobalTheory.KInfLevi.vecMul_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:49:08.790337+00:00
-- url     : https://prove2.me/theorems/8e1806fa-c6a8-5316-9145-f3464c66a4b7
-- title:
--   KInf Levi: vec Mul fix
-- statement:
--   The KInf Levi construction uses the vec Mul fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealLineFirst.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealLineFirst.lean#L30-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_62.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCompactLeviLift
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_14.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineFirst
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.KInfLevi
open Matrix
variable {R : Type} [CommRing R] {d d₁ : ℕ}

theorem GlobalTheory.KInfLevi.vecMul_fix (c : R →+* R) {J K : Matrix (Fin d) (Fin d) R} (hK : Kᵀ * J * K.map c = J)
    {y : Fin d → R} (hy : K *ᵥ y = y) : (J *ᵥ fun i => c (y i)) ᵥ* K = J *ᵥ fun i => c (y i) := by sorry
