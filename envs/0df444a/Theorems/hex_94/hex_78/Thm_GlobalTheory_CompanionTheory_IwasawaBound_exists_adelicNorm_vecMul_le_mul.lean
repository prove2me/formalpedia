-- Prove2me | Theorems.hex_94.hex_78.Thm_GlobalTheory_CompanionTheory_IwasawaBound_exists_adelicNorm_vecMul_le_mul
-- name    : GlobalTheory.CompanionTheory.IwasawaBound.exists_adelicNorm_vecMul_le_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:40.592208+00:00
-- url     : https://prove2.me/theorems/9478ff17-6b80-583e-b8ed-9ffaa7e0c9f5
-- title:
--   Iwasawa Bound: exists adelic Norm vec Mul le mul
-- statement:
--   The Iwasawa Bound construction uses the exists adelic Norm vec Mul le mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdelicNormVecMulLeMul.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsAdelicNormVecMulLeMul.lean#L17-L38

import Mathlib
import Definitions.hex_16.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_TTRANS
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_ee.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdelicNormVecMulLeMul
import Theorems.hex_a0.hex_0e.Thm_GroundTheory_Automorphic_Reduction_exists_adelicNorm_vecMul_le_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwasawaBound
open Matrix GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm

theorem GlobalTheory.CompanionTheory.IwasawaBound.exists_adelicNorm_vecMul_le_mul (h : G2) : ∃ C : ℝ, 1 ≤ C ∧ ∀ y : Fin 2 → 𝔸[ℚ],
    HasFiniteContent y → adelicNorm (y ᵥ* (h : Matrix (Fin 2) (Fin 2) 𝔸[ℚ])) ≤ C * adelicNorm y := by sorry
