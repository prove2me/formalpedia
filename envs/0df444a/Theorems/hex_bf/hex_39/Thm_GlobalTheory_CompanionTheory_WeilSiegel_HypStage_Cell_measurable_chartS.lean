-- Prove2me | Theorems.hex_bf.hex_39.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_Cell_measurable_chartS
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell.measurable_chartS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:31:05.079832+00:00
-- url     : https://prove2.me/theorems/bf395d30-ef3a-5150-b431-59f88fae91b0
-- title:
--   Cell: measurable chart S
-- statement:
--   The Cell construction uses the measurable chart S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FreeCellOpenIndependent.lean#L182-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FreeCellOpenIndependent.lean#L182-L205

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_50.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensor
import Definitions.hex_34.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCellOpenIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStage GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace R] {α : Type} [MeasurableSpace α]
  [MeasurableMul₂ (R ⊗[F] E)] [MeasurableAdd₂ (R ⊗[F] E)] [MeasurableSub₂ (R ⊗[F] E)]

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell.measurable_chartS (σ : E →ₐ[F] E) (hsig : Measurable (sigR R σ))
    (hinv : Measurable (Ring.inverse : R ⊗[F] E → R ⊗[F] E)) {M n : ℕ} (J : Matrix (Fin M) (Fin M) E) :
    Measurable (fun p : (Fin 1 → Fin (M + 2) → R ⊗[F] E) × (Fin 1 → Fin n → R ⊗[F] E) ×
        (Fin 1 → Fin n → R ⊗[F] E) × (Fin n → Fin M → R ⊗[F] E) =>
      chartS R σ J p.1 p.2.1 p.2.2.1 p.2.2.2) := by sorry
