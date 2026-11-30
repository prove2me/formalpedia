-- Prove2me | Theorems.hex_8e.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_quotLIntegral_zero__57bb17bef3de
-- name    : P2M_GlobalTheory_CompanionTheory_UnitFL_quotLIntegral_zero__57bb17bef3de
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:26:03.57137+00:00
-- url     : https://prove2.me/theorems/8ed1fd89-cc43-5b5a-8496-f6fc118c5556
-- title:
--   P2 M Global Theory Companion Theory Unit FL quot LIntegral zero  57bb17bef3de: P2 M Global Theory Companion Theory Unit FL quot LIntegral zero  57bb17bef3de
-- statement:
--   The P2 M Global Theory Companion Theory Unit FL quot LIntegral zero  57bb17bef3de construction uses the P2 M Global Theory Companion Theory Unit FL quot LIntegral zero  57bb17bef3de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L324-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L324-L328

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

theorem P2M_GlobalTheory_CompanionTheory_UnitFL_quotLIntegral_zero__57bb17bef3de {G : Type*} [Group G] [MeasurableSpace G] (μG : Measure G)
    (H : Subgroup G) (μH : Measure H) (F : G → ℝ≥0∞) (hF : ∀ g, F g = 0) :
    quotLIntegral μG H μH F = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«UnitFL».«quotLIntegral_zero'» := P2M_GlobalTheory_CompanionTheory_UnitFL_quotLIntegral_zero__57bb17bef3de
