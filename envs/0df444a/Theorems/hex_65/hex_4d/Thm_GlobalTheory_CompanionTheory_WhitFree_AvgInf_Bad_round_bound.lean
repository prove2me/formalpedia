-- Prove2me | Theorems.hex_65.hex_4d.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Bad_round_bound
-- name    : GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.round_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:06:00.183011+00:00
-- url     : https://prove2.me/theorems/654d3a78-bd5b-59c9-9e3a-708be6df1e25
-- title:
--   Bad: round bound
-- statement:
--   The Bad construction uses the round bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L53-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L53-L67

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_a8.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowth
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad

theorem GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.round_bound (L : ℕ) (u : ℝ) (hu : |u| ≤ 1) :
    round ((L : ℝ) * u) ∈ Finset.Icc (-(L : ℤ)) L ∧ |(L : ℝ) * u - round ((L : ℝ) * u)| ≤ 1 := by sorry
