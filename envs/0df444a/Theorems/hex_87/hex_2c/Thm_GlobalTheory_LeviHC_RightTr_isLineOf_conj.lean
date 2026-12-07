-- Prove2me | Theorems.hex_87.hex_2c.Thm_GlobalTheory_LeviHC_RightTr_isLineOf_conj
-- name    : GlobalTheory.LeviHC.RightTr.isLineOf_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:04:14.583015+00:00
-- url     : https://prove2.me/theorems/872cab19-a2a0-5681-aa0b-b8744753a351
-- title:
--   Right Tr: is Line Of conj
-- statement:
--   The Right Tr construction uses the is Line Of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralElementCommutesTranslates.lean#L42-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralElementCommutesTranslates.lean#L42-L63

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_9a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GelfandTransposeEqOfInvariantWords
import Definitions.hex_fa.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuantumDetCentralCoeffsConj
import Definitions.hex_28.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralElementCommutesTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.RightTr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.LeviHC.RightTr.isLineOf_conj {w : InfinitePlace F} {τ : EmbOver E w} {Z : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → GAd σ J} (hγ : IsLineOf σ J τ Z γ) (a : GAd σ J) :
    IsLineOf σ J τ (GlobalTheory.Orb.archMat σ J τ (projArch σ J w a)⁻¹ * Z * GlobalTheory.Orb.archMat σ J τ (projArch σ J w a))
      (fun t => a⁻¹ * γ t * a) := by sorry
