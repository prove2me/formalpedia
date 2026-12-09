-- Prove2me | Theorems.hex_a0.hex_27.Thm_GlobalTheory_KCoinvGood_ker_eq_of
-- name    : GlobalTheory.KCoinvGood.ker_eq_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T21:04:30.58579+00:00
-- url     : https://prove2.me/theorems/a0271155-e00d-53d6-85ad-18c27d8f9a3b
-- title:
--   KCoinv Good: ker eq of
-- statement:
--   The KCoinv Good construction uses the ker eq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelCoinvariant.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelCoinvariant.lean#L23-L34

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnityStatement
import Definitions.hex_37.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentationSubmoduleFirstFactorStatement
import Definitions.hex_22.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentationSubmoduleSecondFactorStatement
import Definitions.hex_cf.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatLocalApproximationStatement
import Definitions.hex_b2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSpaceStatement
import Definitions.hex_ea.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelCoinvariant
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory GlobalTheory.KCoinvGood

theorem GlobalTheory.KCoinvGood.ker_eq_of {V P : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P] [Nontrivial P]
    (S A : Submodule ℂ V) (p : V →ₗ[ℂ] P) (hA : A ≤ LinearMap.ker p) (honto : S.map p = ⊤)
    (h : S ⊓ LinearMap.ker p = A ∨ S ⊓ LinearMap.ker p = S) : ∀ φ ∈ S, p φ = 0 ↔ φ ∈ A := by sorry
