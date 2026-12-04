-- Prove2me | Theorems.hex_d9.hex_a7.Thm_P2M_PositivityTheory_SiegelWeilFormula_Krd_DM_map_smul___2ef7e3484f4e
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Krd_DM_map_smul___2ef7e3484f4e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:12:48.28159+00:00
-- url     : https://prove2.me/theorems/d9a75a43-b0f7-5d6b-a290-3ebc6bccaa53
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Krd DM map smul   2ef7e3484f4e: P2 M Positivity Theory Siegel Weil Formula Krd DM map smul   2ef7e3484f4e
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Krd DM map smul   2ef7e3484f4e construction uses the P2 M Positivity Theory Siegel Weil Formula Krd DM map smul   2ef7e3484f4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/OrthogonalFormMulTranspose.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/OrthogonalFormMulTranspose.lean#L83-L86

import Definitions.hex_b1.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DenseC
import Definitions.hex_79.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RDIota
import Definitions.hex_a1.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneIso
import Definitions.hex_21.hex_05.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_OrthogonalFormMulTranspose
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd PositivityTheory.SiegelWeilFormula.Krd.DM
open PositivityTheory.SiegelWeilFormula.Krd.DC
variable {n : ℕ}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Krd_DM_map_smul___2ef7e3484f4e (τ : E →+* ℂ) (c : E) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) :
    (c • M).map τ = τ c • M.map τ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Krd».«DM».«map_smul_τ» := P2M_PositivityTheory_SiegelWeilFormula_Krd_DM_map_smul___2ef7e3484f4e
