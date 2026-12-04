-- Prove2me | Theorems.hex_4a.hex_61.Thm_GlobalTheory_CompanionTheory_SW_Dil_pi_smul_nnreal
-- name    : GlobalTheory.CompanionTheory.SW.Dil.pi_smul_nnreal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:09:21.738616+00:00
-- url     : https://prove2.me/theorems/4a612736-d5f0-5d7d-a8b4-072fdd02e293
-- title:
--   Dil: pi smul nnreal
-- statement:
--   The Dil construction uses the pi smul nnreal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanMeasureScalingByUnits.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanMeasureScalingByUnits.lean#L15-L22

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_b6.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianMeasureScalingTransform
import Definitions.hex_81.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoordinateMeasureScalingTensor
import Definitions.hex_b1.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMeasureScalingByUnits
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Dil

theorem GlobalTheory.CompanionTheory.SW.Dil.pi_smul_nnreal {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (c : ι → ℝ≥0) :
    Measure.pi (fun i => c i • μ i) = (∏ i, c i) • Measure.pi μ := by sorry
