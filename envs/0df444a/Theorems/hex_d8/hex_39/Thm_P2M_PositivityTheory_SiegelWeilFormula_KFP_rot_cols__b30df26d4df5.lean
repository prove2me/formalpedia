-- Prove2me | Theorems.hex_d8.hex_39.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFP_rot_cols__b30df26d4df5
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFP_rot_cols__b30df26d4df5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:03:49.776093+00:00
-- url     : https://prove2.me/theorems/d8392c0e-b003-549b-8211-014b45f25041
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFP rot cols  b30df26d4df5: P2 M Positivity Theory Siegel Weil Formula KFP rot cols  b30df26d4df5
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFP rot cols  b30df26d4df5 construction uses the P2 M Positivity Theory Siegel Weil Formula KFP rot cols  b30df26d4df5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/DZMulDZInv.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FiniteLineActions/DZMulDZInv.lean#L17-L33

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

theorem P2M_PositivityTheory_SiegelWeilFormula_KFP_rot_cols__b30df26d4df5 (n m : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) (s : ℤˣ) (t x y : ℝ) (Ww : Matrix (Fin m) (Fin n) ℂ) (D : M2 n)
    (hD : dZ n ζ * D = yrotM n s t * dZ n ζ) :
    Matrix.fromCols ((y : ℂ) • ((-(((s : ℤ) : ℂ) * ζ)) • Ww)) ((x : ℂ) • Ww) * Dᵀ =
      Matrix.fromCols (((y * Real.cos t - x * Real.sin t : ℝ) : ℂ) • ((-(((s : ℤ) : ℂ) * ζ)) • Ww))
        (((x * Real.cos t + y * Real.sin t : ℝ) : ℂ) • Ww) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFP».«rot_cols'» := P2M_PositivityTheory_SiegelWeilFormula_KFP_rot_cols__b30df26d4df5
