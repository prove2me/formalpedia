-- Prove2me | Theorems.hex_4b.hex_7a.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_integral_re_im
-- name    : GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim.integral_re_im
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:06:15.770762+00:00
-- url     : https://prove2.me/theorems/4b7a2d23-2901-5c16-b685-e5f11c90705b
-- title:
--   Lim: integral re im
-- statement:
--   The Lim construction uses the integral re im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DisintegrationAlongContinuousQuotientMap.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DisintegrationAlongContinuousQuotientMap.lean#L91-L96

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_05.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationAlongContinuousQuotientMap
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

theorem GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim.integral_re_im {α : Type} [MeasurableSpace α] {ρ : Measure α} {a b : α → ℝ}
    (ha : Integrable a ρ) (hb : Integrable b ρ) :
    ∫ x, ((a x : ℂ) + (b x : ℂ) * Complex.I) ∂ρ =
      ((∫ x, a x ∂ρ : ℝ) : ℂ) + ((∫ x, b x ∂ρ : ℝ) : ℂ) * Complex.I := by sorry
