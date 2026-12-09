-- Prove2me | Theorems.hex_94.hex_df.Thm_GlobalTheory_T_orbit_finiteness_of_lattice_bound
-- name    : GlobalTheory.T.orbit_finiteness_of_lattice_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T03:15:27.316962+00:00
-- url     : https://prove2.me/theorems/94df829b-8b3b-5433-a49e-8df8505167f5
-- title:
--   T: orbit finiteness of lattice bound
-- statement:
--   The T construction uses the orbit finiteness of lattice bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrbitFinitenessOfLatticeBoundStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrbitFinitenessOfLatticeBoundStatement.lean#L15-L16

import Mathlib
import Definitions.hex_fd.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitFinitenessOfLatticeBound
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_8e.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitFinitenessOfLatticeBoundStatement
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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.orbit_finiteness_of_lattice_bound : LatBound → OrbFin := by sorry
