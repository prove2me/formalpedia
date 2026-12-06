-- Prove2me | Theorems.hex_d4.hex_6c.Thm_GlobalTheory_ConjSize_isNatDatum_comp
-- name    : GlobalTheory.ConjSize.isNatDatum_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:43:29.714501+00:00
-- url     : https://prove2.me/theorems/d46cf7af-5b58-5bb8-a3c5-25277d867ad6
-- title:
--   Conj Size: is Nat Datum comp
-- statement:
--   The Conj Size construction uses the is Nat Datum comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ArchFlip.lean#L215-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ArchFlip.lean#L215-L262

import Mathlib
import Definitions.hex_c6.hex_4a.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchSz
import Definitions.hex_ba.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OppositePathLocalTotalTensorMemCoefficientField
import Definitions.hex_10.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRamifiedCharDetSingularMatrixCosetEqZero
import Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialFourierSumInverseOfLatticeDepth
import Definitions.hex_da.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlLatCongMove
import Definitions.hex_37.hex_64.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsMemKOEqStdFrameMulOfIsPrimFrameFin
import Definitions.hex_03.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarVolKOLeResCardPowOfCongruenceLe
import Definitions.hex_fe.hex_a9.Def_Development_AutomorphicArithmetic_DivisorFrames_UnramifiedCharacterInvariant
import Definitions.hex_c6.hex_8c.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ArchFlip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil ValuativeRel Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasMat
open GlobalTheory GlobalTheory.ConjSize
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {K : Type} [Field K] {ι τ : K →+* ℂ}
variable [MeasurableSpace k] [BorelSpace k]
omit [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.ConjSize.isNatDatum_comp {A A' D : Type} [Fintype A'] [DecidableEq A'] [Fintype D] [DecidableEq D] (σ : A ⊕ A' ≃ D)
    {ϖ : kˣ} {e : ℕ} (c : D → kˣ) {Ψ : Matrix A' D k → ℂ} (hΨ : HasDepth ϖ e (diagLat c) Ψ) {κ : GL D k} (hκ : κ ∈ KO k D) :
    IsNatDatum ϖ e fun g : Matrix A' A' k => Ψ (g * (Y0 k σ * (κ * diagGL c).val)) := by sorry
