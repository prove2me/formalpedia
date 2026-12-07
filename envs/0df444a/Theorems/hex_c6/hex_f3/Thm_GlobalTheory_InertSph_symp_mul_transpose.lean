-- Prove2me | Theorems.hex_c6.hex_f3.Thm_GlobalTheory_InertSph_symp_mul_transpose
-- name    : GlobalTheory.InertSph.symp_mul_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:17.9265+00:00
-- url     : https://prove2.me/theorems/c6f35349-1548-579a-95d2-59105f55b1da
-- title:
--   Inert Sph: symp mul transpose
-- statement:
--   The Inert Sph construction uses the symp mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryStabilizerPreservesVacuumConditionAtPlace.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryStabilizerPreservesVacuumConditionAtPlace.lean#L25-L36

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_48.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryAdelicSchwartzOfNonzeroLocalStatement
import Definitions.hex_96.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryStabilizerPreservesVacuumConditionAtPlace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertSph
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.InertSph.symp_mul_transpose {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (c : A →ₐ[R] A) {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (ξ : A) (JA : Matrix α α A)
    (JB : Matrix β β A) (g : Matrix β β A) (hg : gᵀ * JB * g.map c = JB) (x : Matrix α β A) :
    symp c ξ JA JB (x * gᵀ) (x * gᵀ) = symp c ξ JA JB x x := by sorry
