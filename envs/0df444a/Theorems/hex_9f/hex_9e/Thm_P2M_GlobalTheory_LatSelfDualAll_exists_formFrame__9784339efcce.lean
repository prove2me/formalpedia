-- Prove2me | Theorems.hex_9f.hex_9e.Thm_P2M_GlobalTheory_LatSelfDualAll_exists_formFrame__9784339efcce
-- name    : P2M_GlobalTheory_LatSelfDualAll_exists_formFrame__9784339efcce
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T21:16:54.521256+00:00
-- url     : https://prove2.me/theorems/9f9e73b6-06a8-5ffe-b2ca-2863f073bb03
-- title:
--   P2 M Global Theory Lat Self Dual All exists form Frame  9784339efcce: P2 M Global Theory Lat Self Dual All exists form Frame  9784339efcce
-- statement:
--   The P2 M Global Theory Lat Self Dual All exists form Frame  9784339efcce construction uses the P2 M Global Theory Lat Self Dual All exists form Frame  9784339efcce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergLatticeSelfDualEveryFinitePlace.lean#L92-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergLatticeSelfDualEveryFinitePlace.lean#L92-L118

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_6f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergLatticeSelfDualEveryFinitePlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_StdDual_one_le_codiff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.Idele WithZero
open scoped TensorProduct Matrix nonZeroDivisors
open GlobalTheory.StdDual (codiff codiff_ne_zero one_le_codiff)
noncomputable section
open GlobalTheory GlobalTheory.LatSelfDualAll
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_LatSelfDualAll_exists_formFrame__9784339efcce (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hJ : J.det ≠ 0)
    (L : Submodule (𝓞 E) (Fin n → E)) (hL : L.IsLattice E)
    (hdual : ∀ y, (∀ x ∈ L, form σ J y x ∈ (algebraMap (𝓞 E) E).range) → y ∈ L) :
    ∃ (k : ℕ) (S T : Matrix (Fin n) (Fin k) E), (∀ j, (fun i => S i j) ∈ L) ∧ (∀ j, (fun i => T i j) ∈ L) ∧
      (∀ j, ∀ x ∈ L, form σ J (fun i => T i j) x ∈ (algebraMap (𝓞 E) E).range) ∧ T * (J * S.map σ)ᵀ = 1 := by sorry

alias «GlobalTheory».«LatSelfDualAll».«exists_formFrame'» := P2M_GlobalTheory_LatSelfDualAll_exists_formFrame__9784339efcce
