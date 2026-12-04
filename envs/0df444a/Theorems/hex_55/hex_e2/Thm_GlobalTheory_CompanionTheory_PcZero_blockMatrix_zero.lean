-- Prove2me | Theorems.hex_55.hex_e2.Thm_GlobalTheory_CompanionTheory_PcZero_blockMatrix_zero
-- name    : GlobalTheory.CompanionTheory.PcZero.blockMatrix_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:07:15.930513+00:00
-- url     : https://prove2.me/theorems/55e2db46-249e-5303-adfd-528d153028e4
-- title:
--   Pc Zero: block Matrix zero
-- statement:
--   The Pc Zero construction uses the block Matrix zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialCoefficientRankZero.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialCoefficientRankZero.lean#L14-L23

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_1d.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialCoefficientRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcZero

theorem GlobalTheory.CompanionTheory.PcZero.blockMatrix_zero {R : Type} [Zero R] {p : ℕ} (hn : 0 + p = p) (a : Matrix (Fin 0) (Fin 0) R)
    (b : Matrix (Fin 0) (Fin p) R) (c : Matrix (Fin p) (Fin 0) R) : bl hn a b c 0 = 0 := by sorry
