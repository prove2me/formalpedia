-- Prove2me | Theorems.hex_c5.hex_23.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_cplx_identity
-- name    : GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim.cplx_identity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:05:23.826932+00:00
-- url     : https://prove2.me/theorems/c523121c-5c12-58c9-8c0b-2b62d81568b3
-- title:
--   Lim: cplx identity
-- statement:
--   The Lim construction uses the cplx identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DisintegrationAlongContinuousQuotientMap.lean#L349-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DisintegrationAlongContinuousQuotientMap.lean#L349-L392

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_05.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationAlongContinuousQuotientMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim.cplx_identity [IsFiniteMeasureOnCompacts ν] (hUm : MeasurableSet U)
    (hι : Function.Injective ι) (hf : ∀ X, ι (q X) = f X)
    (h : IsFibreFamily μ f ι U ν Set.univ m) (hq : Continuous q)
    {φ : V → ℂ} (hφ : Continuous φ) (hφμ : Integrable φ μ)
    {χ : V → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hχ01 : ∀ X, 0 ≤ χ X ∧ χ X ≤ 1)
    {s : H → ℝ} (hsc : Continuous s) (hss : HasCompactSupport s) (hs0 : ∀ y, 0 ≤ s y) :
    ∫ X, φ X * (χ X : ℂ) * (s (q X) : ℂ) ∂μ = ∫ b, (s b : ℂ) * ∫ X, φ X * (χ X : ℂ) ∂(m b) ∂ν := by sorry
