-- Prove2me | Theorems.hex_7f.hex_eb.Thm_GlobalTheory_KFinDecay_le_of_dense
-- name    : GlobalTheory.KFinDecay.le_of_dense
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:09:26.786774+00:00
-- url     : https://prove2.me/theorems/7febbf75-b11b-55d2-8d94-024adb4b59a6
-- title:
--   KFin Decay: le of dense
-- statement:
--   The KFin Decay construction uses the le of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoefficientDecayKFiniteSecondVector.lean#L42-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoefficientDecayKFiniteSecondVector.lean#L42-L89

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_e2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IrreducibleKStableFiniteSubspace
import Definitions.hex_c3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactUnitaryFiniteInvariantSubspace
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_07.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientDecayKFiniteSecondVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory
open GlobalTheory GlobalTheory.KFinDecay
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem GlobalTheory.KFinDecay.le_of_dense (π : K →* (H →L[ℂ] H)) (hiso : ∀ k x, ‖π k x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun k => π k x) (Ds : Submodule ℂ H) (hD : Dense (Ds : Set H))
    (hT : ∀ u ∈ Ds, ∀ w, (∫ k, InnerProductSpace.rankOne ℂ (π k u) (π k u) ∂μ) w ∈ Ds)
    (Y : Submodule ℂ H) (hYf : FiniteDimensional ℂ Y)
    (hY : ∀ B : H →L[ℂ] H, (∀ k x, B (π k x) = π k (B x)) → ∀ y ∈ Y, B y ∈ Y) : Y ≤ Ds := by sorry
