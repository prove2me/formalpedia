-- Prove2me | Theorems.hex_9c.hex_5b.Thm_GlobalTheory_LeviHC_PlaceComm_lineDer_comm
-- name    : GlobalTheory.LeviHC.PlaceComm.lineDer_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:45:58.850486+00:00
-- url     : https://prove2.me/theorems/9c5b6e09-071a-55c7-8203-610ac38367d9
-- title:
--   Place Comm: line Der comm
-- statement:
--   The Place Comm construction uses the line Der comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationsCommuteDistinctPlaces.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationsCommuteDistinctPlaces.lean#L25-L34

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivative
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationsCommuteDistinctPlaces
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
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.PlaceComm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {w w' : InfinitePlace F} {τ : EmbOver E w} {τ' : EmbOver E w'} {Z Z' : Matrix (Fin n) (Fin n) ℂ}
  {γ δ : ℝ → GAd σ J}

theorem GlobalTheory.LeviHC.PlaceComm.lineDer_comm (h : IsCMExt F E σ) (hw : w ≠ w') (hγ : IsLineOf σ J τ Z γ) (hδ : IsLineOf σ J τ' Z' δ)
    {φ : GAd σ J → ℂ} (hφ : IsSm σ J φ) :
    GlobalTheory.SiegelSet.lineDer γ (GlobalTheory.SiegelSet.lineDer δ φ) = GlobalTheory.SiegelSet.lineDer δ (GlobalTheory.SiegelSet.lineDer γ φ) := by sorry
