-- Prove2me | Theorems.hex_51.hex_34.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_sigmaGL_incl__13f298c7ba66
-- name    : P2M_GlobalTheory_CompanionTheory_UnitFL_sigmaGL_incl__13f298c7ba66
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:13:54.782954+00:00
-- url     : https://prove2.me/theorems/513461a5-d55c-4bc2-895f-611a29b4144d
-- title:
--   P2 M Global Theory Companion Theory Unit FL sigma GL incl  13f298c7ba66: P2 M Global Theory Companion Theory Unit FL sigma GL incl  13f298c7ba66
-- statement:
--   The P2 M Global Theory Companion Theory Unit FL sigma GL incl  13f298c7ba66 construction uses the P2 M Global Theory Companion Theory Unit FL sigma GL incl  13f298c7ba66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L175-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L175-L179

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]

theorem P2M_GlobalTheory_CompanionTheory_UnitFL_sigmaGL_incl__13f298c7ba66 {n : ℕ} (σ : E ≃ₐ[k] E) (y : GL (Fin n) k) :
    sigmaGL σ (incl y : GL (Fin n) E) = incl y := by sorry

alias «GlobalTheory».«CompanionTheory».«UnitFL».«sigmaGL_incl'» := P2M_GlobalTheory_CompanionTheory_UnitFL_sigmaGL_incl__13f298c7ba66
