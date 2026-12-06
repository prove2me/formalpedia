-- Prove2me | Theorems.hex_8f.hex_20.Thm_GlobalTheory_ThK_FlagPar_mem_unipCols_iff
-- name    : GlobalTheory.ThK.FlagPar.mem_unipCols_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:07:21.975049+00:00
-- url     : https://prove2.me/theorems/8f205173-90da-5cfc-a64b-655f62f8bbd4
-- title:
--   Flag Par: mem unip Cols iff
-- statement:
--   The Flag Par construction uses the mem unip Cols iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipParLeUnipFlag.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipParLeUnipFlag.lean#L118-L121

import Mathlib
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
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

theorem GlobalTheory.ThK.FlagPar.mem_unipCols_iff {u : UA σ J} : u ∈ unipCols σ J X I ↔
    mat u * X = X * (1 : GL (Fin r) (AE F E)).1 ∧
      ∀ z, ∃ a, mat u *ᵥ (I *ᵥ z) = I *ᵥ ((1 : GL (Fin m) (AE F E)).1 *ᵥ z) + X *ᵥ a := by sorry
