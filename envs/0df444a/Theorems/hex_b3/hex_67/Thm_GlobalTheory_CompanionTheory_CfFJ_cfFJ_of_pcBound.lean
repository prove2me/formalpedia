-- Prove2me | Theorems.hex_b3.hex_67.Thm_GlobalTheory_CompanionTheory_CfFJ_cfFJ_of_pcBound
-- name    : GlobalTheory.CompanionTheory.CfFJ.cfFJ_of_pcBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:25:46.051711+00:00
-- url     : https://prove2.me/theorems/b3671072-7dd1-5799-ac89-0e7db9f6b299
-- title:
--   Cf FJ: cf FJ of pc Bound
-- statement:
--   The Cf FJ construction uses the cf FJ of pc Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierJacobiCoefficientOfBound.lean#L50-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierJacobiCoefficientOfBound.lean#L50-L135

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_bc.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCharacterContinuousUnit
import Definitions.hex_52.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CircleZero
import Definitions.hex_7f.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierJacobiCoefficientOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CfFJ
open Metric Set
variable {D : D7} {n ρ p : ℕ}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.CfFJ.cfFJ_of_pcBound : PcBound → CfFJ := by sorry
