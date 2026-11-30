-- Prove2me | Theorems.hex_48.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_HT_EigDim_sum_embedding_dualInt
-- name    : GlobalTheory.CompanionTheory.Ar.HT.EigDim.sum_embedding_dualInt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:56:28.29067+00:00
-- url     : https://prove2.me/theorems/48d6b06a-ebc9-48b1-9fa3-07e4bbd289b2
-- title:
--   Eig Dim: sum embedding dual Int
-- statement:
--   The Eig Dim construction uses the sum embedding dual Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SumEmbeddingDualInt.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SumEmbeddingDualInt.lean#L18-L28

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_03.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumEmbeddingDualInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.EigDim
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatBasic
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
  {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.Ar.HT.EigDim.sum_embedding_dualInt [IsAlgClosed K] [CharZero K]
    (k : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :
    ∑ σ : E →+* K, σ (dualInt E k) = (((RingOfIntegers.basis E).repr 1 k : ℤ) : K) := by sorry
