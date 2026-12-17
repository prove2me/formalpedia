-- Prove2me | Theorems.hex_86.hex_4c.Thm_GlobalTheory_BadPt_TwoLagr_det_mem
-- name    : GlobalTheory.BadPt.TwoLagr.det_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:32:20.648178+00:00
-- url     : https://prove2.me/theorems/864c06bf-1e20-57e7-825c-dcd9f7de8a37
-- title:
--   Two Lagr: det mem
-- statement:
--   The Two Lagr construction uses the det mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedLatticeLagrangianSymplectic.lean#L166-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedLatticeLagrangianSymplectic.lean#L166-L171

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_6a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedLatticeLagrangianSymplectic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_d9.Thm_Formalism_L2_LamCM_A2_det_mem
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_02.hex_b2.Thm_GlobalTheory_CombMinor_det_mem
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_63.hex_cc.Thm_GlobalTheory_FrameCmp_TraitCmp_det_mem
import Theorems.hex_47.hex_5e.Thm_GlobalTheory_HolEval_det_mem
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_13.hex_5f.Thm_GlobalTheory_OneBasis_Places_det_mem
import Theorems.hex_95.hex_f1.Thm_GlobalTheory_SS_Ord_det_mem
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_60.hex_43.Thm_GlobalTheory_ZH_MinorBundle_det_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.BadPt
open GlobalTheory.BadPt.TwoLagr
open Module
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type*} [AddCommGroup H] [Module K H] [Module R H] [IsScalarTower R K H]
  [Module.Finite K H] {β : LinearMap.BilinForm K H}
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

theorem GlobalTheory.BadPt.TwoLagr.det_mem {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K}
    (h : ∀ i j, A i j ∈ (1 : Submodule R K)) : ∃ A₀ : Matrix ι ι R, A = A₀.map (algebraMap R K) ∧
      A.det = algebraMap R K A₀.det := by sorry
