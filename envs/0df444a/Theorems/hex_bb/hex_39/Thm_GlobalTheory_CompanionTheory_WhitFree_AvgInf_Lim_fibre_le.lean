-- Prove2me | Theorems.hex_bb.hex_39.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_fibre_le
-- name    : GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim.fibre_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:06:20.779227+00:00
-- url     : https://prove2.me/theorems/bb39b3c8-a69b-5254-9983-1c350e299c4f
-- title:
--   Lim: fibre le
-- statement:
--   The Lim construction uses the fibre le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DisintegrationAlongContinuousQuotientMap.lean#L110-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DisintegrationAlongContinuousQuotientMap.lean#L110-L166

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_05.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationAlongContinuousQuotientMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim
open Filter Topology
variable {V H Z : Type} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace H] [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure V} {ν : Measure H} {f : V → Z} {ι : H → Z} {q : V → H} {U : Set V} {m : H → Measure V}

theorem GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim.fibre_le [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
    (hι : Function.Injective ι) (hf : ∀ X, ι (q X) = f X)
    (h : IsFibreFamily μ f ι U ν Set.univ m) (hq : Measurable q) {φ : V → ℂ} {A : Set V}
    (hA : MeasurableSet A) {e : ℝ≥0∞}
    (hY : ∀ Y, MeasurableSet Y → ∫⁻ X in Aᶜ ∩ q ⁻¹' Y, ‖φ X‖ₑ ∂μ ≤ e * ν Y)
    {g : V → ℝ} (hgc : Continuous g) (hgs : HasCompactSupport g) (hgU : tsupport g ⊆ U)
    (hg0 : ∀ X, 0 ≤ g X) (hgA : ∀ X ∈ A, g X = 0) (hgφ : ∀ X, g X ≤ ‖φ X‖) (c : H) :
    ∫⁻ X, ENNReal.ofReal (g X) ∂(m c) ≤ e := by sorry
