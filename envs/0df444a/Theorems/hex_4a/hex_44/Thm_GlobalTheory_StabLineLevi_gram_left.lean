-- Prove2me | Theorems.hex_4a.hex_44.Thm_GlobalTheory_StabLineLevi_gram_left
-- name    : GlobalTheory.StabLineLevi.gram_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:46:11.561498+00:00
-- url     : https://prove2.me/theorems/4a4474d3-c19b-5a0e-854d-86595c0c884b
-- title:
--   Stab Line Levi: gram left
-- statement:
--   The Stab Line Levi construction uses the gram left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLeviUnipotentSplit.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLeviUnipotentSplit.lean#L80-L86

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StabLineLevi
open Matrix
variable {R : Type} [CommRing R] (c : R →+* R) {d k : ℕ}
variable {c}
variable {J : Matrix (Fin d) (Fin d) R} {ι : Matrix (Fin d) (Fin k) R} {π : Matrix (Fin k) (Fin d) R} {x y : Fin d → R}
variable (hD : vecMulVec x (J *ᵥ fun i => c (y i)) + ι * π - vecMulVec y (J *ᵥ fun i => c (x i)) = 1)
include hD

theorem GlobalTheory.StabLineLevi.gram_left (hxι : x ᵥ* (J * ι.map c) = 0) (hyι : y ᵥ* (J * ι.map c) = 0) :
    J * ι.map c = πᵀ * (ιᵀ * J * ι.map c) := by sorry
