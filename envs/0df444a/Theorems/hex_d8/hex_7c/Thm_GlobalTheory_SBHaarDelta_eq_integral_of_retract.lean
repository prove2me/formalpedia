-- Prove2me | Theorems.hex_d8.hex_7c.Thm_GlobalTheory_SBHaarDelta_eq_integral_of_retract
-- name    : GlobalTheory.SBHaarDelta.eq_integral_of_retract
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:04:14.28343+00:00
-- url     : https://prove2.me/theorems/d87cebd0-0ad0-54ff-b5d3-c94ad4979768
-- title:
--   SBHaar Delta: eq integral of retract
-- statement:
--   The SBHaar Delta construction uses the eq integral of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvertibleTranslateSchwartzFunctional.lean#L149-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvertibleTranslateSchwartzFunctional.lean#L149-L192

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_08.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetEqSumIndicatorOfPeriodic
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleTranslateSchwartzFunctional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
open GlobalTheory GlobalTheory.SBHaarDelta
open scoped Topology
variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

theorem GlobalTheory.SBHaarDelta.eq_integral_of_retract [NonarchimedeanAddGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] {X : Type} [AddCommGroup X] [TopologicalSpace X]
    [NonarchimedeanAddGroup X] [LocallyCompactSpace X] [T2Space X] (ι : G → X) (π : X → G) (hι : Continuous ι)
    (hπ : Continuous π) (hιa : ∀ g h, ι (g + h) = ι g + ι h) (hπa : ∀ x y, π (x + y) = π x + π y)
    (hπι : ∀ g, π (ι g) = g) (Λ : (X → ℂ) → ℂ) (hadd : ∀ f ∈ SB X, ∀ g ∈ SB X, Λ (f + g) = Λ f + Λ g)
    (hsmul : ∀ z : ℂ, ∀ f ∈ SB X, Λ (z • f) = z * Λ f)
    (hinv : ∀ f ∈ SB X, ∀ g : G, Λ (fun x => f (x + ι g)) = Λ f)
    (hvan : ∀ f ∈ SB X, (∀ g, f (ι g) = 0) → Λ f = 0) :
    ∃ κ : ℂ, ∀ f ∈ SB X, (fun g => f (ι g)) ∈ SB G ∧ Λ f = κ * ∫ g, f (ι g) ∂μ := by sorry
