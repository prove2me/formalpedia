-- Prove2me | Theorems.hex_a8.hex_dd.Thm_PositivityTheory_SiegelWeilFormula_KFP_dZ_mul_dZ_inv
-- name    : PositivityTheory.SiegelWeilFormula.KFP.dZ_mul_dZ_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:03:04.263303+00:00
-- url     : https://prove2.me/theorems/a8dd11da-c078-59af-8951-5dfc3ecf7f92
-- title:
--   KFP: d Z mul d Z inv
-- statement:
--   The KFP construction uses the d Z mul d Z inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/DZMulDZInv.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/DZMulDZInv.lean#L13-L15

import Definitions.hex_bf.hex_f1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealAdelicFockSpace_FinOneMulEqZeroIff
import Definitions.hex_44.hex_47.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FiniteLineActions_DZMulDZInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.KFP.dZ_mul_dZ_inv (n : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) : dZ n ζ⁻¹ * dZ n ζ = 1 := by sorry
