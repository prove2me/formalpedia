-- Prove2me | Theorems.hex_54.hex_d5.Thm_P2M_GlobalTheory_JR_GLift_act_mul__74820a9fef4f
-- name    : P2M_GlobalTheory_JR_GLift_act_mul__74820a9fef4f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:23:05.586484+00:00
-- url     : https://prove2.me/theorems/54d5fd28-1b3f-5447-ad5d-f252ec730b76
-- title:
--   P2 M Global Theory JR GLift act mul  74820a9fef4f: P2 M Global Theory JR GLift act mul  74820a9fef4f
-- statement:
--   The P2 M Global Theory JR GLift act mul  74820a9fef4f construction uses the P2 M Global Theory JR GLift act mul  74820a9fef4f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlOrbitalIntegralUnitLiftLastBasisReduce.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlOrbitalIntegralUnitLiftLastBasisReduce.lean#L22-L24

import Mathlib
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMulApplyLeOne
import Definitions.hex_0c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralSumIndicatorTranslate
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeneralLinearHaarIsMulRightInvariantUnramified
import Definitions.hex_d0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisTransferFactorKrylovDet
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BorderedConjugationDiagOneLiftBlockMatrixStatement
import Definitions.hex_f1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitIndicatorGLBlockLiftBlockMatrixWithLastBasisStatement
import Definitions.hex_da.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitIndicatorGLBlockGlBorderedConjugationActionIStatement
import Definitions.hex_05.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisTransferFactorGlBorderedConjugationStatement
import Definitions.hex_79.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralGLMulDiagOneOfUnitIndicatorLiftNeZStatement
import Definitions.hex_95.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasCompactSupportJacquetRallisOrbitalIntegrandStatement
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClosedEmbeddingDiagOneGeneralLinearEmbeddingStatement
import Definitions.hex_1c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralGLSetIsOpenAndIsCompactStatement
import Definitions.hex_c8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PreimageDiagOneGeneralLinearEmbeddingIntegralGLSStatement
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlOrbitalIntegralUnitLiftLastBasisReduce
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_42.hex_f5.Thm_P2M_GlobalTheory_JR_NormalFormL_act_mul__049dd60a3f1d
import Theorems.hex_cd.hex_75.Thm_P2M_ReciprocityTheory_ChartRestriction_G_I2_act_mul__84e45c71f726

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.GLift

theorem P2M_GlobalTheory_JR_GLift_act_mul__74820a9fef4f {k : Type} [CommRing k] {n : ℕ} (g h : GL (Fin n) k) (Y : Gl n k) :
    act (g * h) Y = act g (act h Y) := by sorry

alias «GlobalTheory».«JR».«GLift».«act_mul'» := P2M_GlobalTheory_JR_GLift_act_mul__74820a9fef4f
