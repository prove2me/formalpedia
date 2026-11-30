-- Prove2me | Theorems.hex_ad.hex_8c.Thm_GlobalTheory_CompanionTheory_UnitFL_measurable_unitFn_comp
-- name    : GlobalTheory.CompanionTheory.UnitFL.measurable_unitFn_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:13:59.995313+00:00
-- url     : https://prove2.me/theorems/ad8cf2d6-78a0-4875-93b2-81a7b63b2359
-- title:
--   Unit FL: measurable unit Fn comp
-- statement:
--   The Unit FL construction uses the measurable unit Fn comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L356-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L356-L374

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

theorem GlobalTheory.CompanionTheory.UnitFL.measurable_unitFn_comp {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (K : Subgroup G) (hK : IsOpen (K : Set G)) (f : G → GL (Fin n) F)
    (hf : ∀ g, ∀ κ ∈ K, f g ∈ unitGL (n := Fin n) F → f (g * κ) ∈ unitGL (n := Fin n) F) :
    Measurable (fun g => unitFn (n := Fin n) F (f g)) := by sorry
