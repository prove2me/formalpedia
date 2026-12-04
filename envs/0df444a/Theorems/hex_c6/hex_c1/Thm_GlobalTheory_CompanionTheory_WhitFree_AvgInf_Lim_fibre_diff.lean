-- Prove2me | Theorems.hex_c6.hex_c1.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_fibre_diff
-- name    : GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim.fibre_diff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:06:54.525707+00:00
-- url     : https://prove2.me/theorems/c6c1eb64-b9a2-5bf4-b31a-fd64cd0800d0
-- title:
--   Lim: fibre diff
-- statement:
--   The Lim construction uses the fibre diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DisintegrationAlongContinuousQuotientMap.lean#L252-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DisintegrationAlongContinuousQuotientMap.lean#L252-L264

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_05.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationAlongContinuousQuotientMap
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

theorem GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim.fibre_diff {φ : V → ℂ} {χ : V → ℝ} {c : H} (h1 : Integrable φ (m c))
    (h2 : Integrable (fun X => φ X * (χ X : ℂ)) (m c)) (hχ01 : ∀ X, 0 ≤ χ X ∧ χ X ≤ 1) {ε : ℝ}
    (hε : 0 ≤ ε) (ht : ∫⁻ X, ‖φ X‖ₑ * ENNReal.ofReal (1 - χ X) ∂(m c) ≤ ENNReal.ofReal ε) :
    ‖∫ X, φ X ∂(m c) - ∫ X, φ X * (χ X : ℂ) ∂(m c)‖ ≤ ε := by sorry
