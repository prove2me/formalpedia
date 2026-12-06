-- Prove2me | Theorems.hex_aa.hex_2c.Thm_GlobalTheory_StdPar_PlaneStep_col_succ
-- name    : GlobalTheory.StdPar.PlaneStep.col_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:33:53.833724+00:00
-- url     : https://prove2.me/theorems/aa2cf08d-0d71-529b-838a-529590f429a7
-- title:
--   Plane Step: col succ
-- statement:
--   The Plane Step construction uses the col succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneUnipotentIntegral.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneUnipotentIntegral.lean#L32-L36

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_1e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicUnipotentMono
import Definitions.hex_13.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneUnipotentIntegral
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open Matrix
noncomputable section
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.StdPar GlobalTheory.StdPar.PlaneStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n n₁ r : ℕ} {H : Plane E n n₁}

theorem GlobalTheory.StdPar.PlaneStep.col_succ {X' : Matrix (Fin n) (Fin (r + 1)) E} {Xf : Matrix (Fin n₁) (Fin r) E}
    (hXs : ∀ (k : Fin n) (i : Fin r), X' k i.succ = (H.ι * Xf) k i) (i : Fin r) :
    (GlobalTheory.SiegelSet.adMat F X')ᵀ i.succ = incM F H.ι *ᵥ (GlobalTheory.SiegelSet.adMat F Xf)ᵀ i := by sorry
