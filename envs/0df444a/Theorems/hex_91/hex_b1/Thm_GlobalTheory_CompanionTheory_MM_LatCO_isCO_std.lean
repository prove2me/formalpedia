-- Prove2me | Theorems.hex_91.hex_b1.Thm_GlobalTheory_CompanionTheory_MM_LatCO_isCO_std
-- name    : GlobalTheory.CompanionTheory.MM.LatCO.isCO_std
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:00:55.861264+00:00
-- url     : https://prove2.me/theorems/91b18372-8fc1-5385-8e04-0403d52a9eff
-- title:
--   Lat CO: is CO std
-- statement:
--   The Lat CO construction uses the is CO std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatAtIsCO.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatAtIsCO.lean#L27-L37

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_71.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatAtIsCO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM GlobalTheory.CompanionTheory.MM.LatCO

theorem GlobalTheory.CompanionTheory.MM.LatCO.isCO_std {D : D7} {n : ℕ} (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.host.F)) :
    PositivityTheory.SiegelWeilFormula.Gen.IsCO (latLoc D.host.F (stdLattice D.host.E n) v).toAddSubgroup := by sorry
