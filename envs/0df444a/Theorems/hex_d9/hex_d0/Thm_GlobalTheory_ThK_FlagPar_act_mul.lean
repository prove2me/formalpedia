-- Prove2me | Theorems.hex_d9.hex_d0.Thm_GlobalTheory_ThK_FlagPar_act_mul
-- name    : GlobalTheory.ThK.FlagPar.act_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:06:47.373392+00:00
-- url     : https://prove2.me/theorems/d9d01efe-b2f8-5a1f-8618-5a7a169bc023
-- title:
--   Flag Par: act mul
-- statement:
--   The Flag Par construction uses the act mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipParLeUnipFlag.lean#L104-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipParLeUnipFlag.lean#L104-L116

import Mathlib
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Theorems.hex_23.hex_68.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_act_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FlagPar
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d r m : ℕ} {J : Matrix (Fin d) (Fin d) E} {X : Matrix (Fin d) (Fin r) (AE F E)}
  {I : Matrix (Fin d) (Fin m) (AE F E)}

theorem GlobalTheory.ThK.FlagPar.act_mul {u v : UA σ J} {A A' : GL (Fin r) (AE F E)} {D D' : GL (Fin m) (AE F E)}
    (h : mat u * X = X * A.1 ∧ ∀ z, ∃ a, mat u *ᵥ (I *ᵥ z) = I *ᵥ (D.1 *ᵥ z) + X *ᵥ a)
    (h' : mat v * X = X * A'.1 ∧ ∀ z, ∃ a, mat v *ᵥ (I *ᵥ z) = I *ᵥ (D'.1 *ᵥ z) + X *ᵥ a) :
    mat (u * v) * X = X * (A * A').1 ∧ ∀ z, ∃ a, mat (u * v) *ᵥ (I *ᵥ z) = I *ᵥ ((D * D').1 *ᵥ z) + X *ᵥ a := by sorry
