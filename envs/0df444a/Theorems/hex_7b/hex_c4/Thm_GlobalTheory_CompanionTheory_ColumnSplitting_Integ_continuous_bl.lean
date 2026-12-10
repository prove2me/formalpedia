-- Prove2me | Theorems.hex_7b.hex_c4.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_Integ_continuous_bl
-- name    : GlobalTheory.CompanionTheory.ColumnSplitting.Integ.continuous_bl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:31:31.690886+00:00
-- url     : https://prove2.me/theorems/7bc44d93-6bac-58d5-8c32-a21ed89cd4e3
-- title:
--   Integ: continuous bl
-- statement:
--   The Integ construction uses the continuous bl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableThetaKernelProduct.lean#L107-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableThetaKernelProduct.lean#L107-L108

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_54.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSchwartzAHaar
import Definitions.hex_99.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralShiftHerm
import Definitions.hex_51.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfinite
import Definitions.hex_46.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacobiMapsExist
import Definitions.hex_bb.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableThetaKernelProduct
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
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting
open GlobalTheory.CompanionTheory.ColumnSplitting.Integ
variable {D : D7} {n t : ℕ} {B W : HSp D}

theorem GlobalTheory.CompanionTheory.ColumnSplitting.Integ.continuous_bl {r t n : ℕ} (hn : r + t = n) : Continuous fun y : Mx D r t => (bl hn 1 y 0 1 : Mx D n n) := by sorry
