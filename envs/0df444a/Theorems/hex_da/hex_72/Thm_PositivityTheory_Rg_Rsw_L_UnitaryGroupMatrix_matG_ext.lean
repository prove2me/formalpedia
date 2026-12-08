-- Prove2me | Theorems.hex_da.hex_72.Thm_PositivityTheory_Rg_Rsw_L_UnitaryGroupMatrix_matG_ext
-- name    : PositivityTheory.Rg.Rsw.L.UnitaryGroupMatrix.matG_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:41:14.885472+00:00
-- url     : https://prove2.me/theorems/da72a9ef-14f0-5eb2-b184-89da9219e300
-- title:
--   Unitary Group Matrix: mat G ext
-- statement:
--   The Unitary Group Matrix construction uses the mat G ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/MatGExt.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/MatGExt.lean#L23-L24

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_46.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacobiMapsExist
import Definitions.hex_a5.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryUnnSubgroupEqTopOfLeviUnipotentWeylStatement
import Definitions.hex_27.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_MatGExt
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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.CompanionTheory.JacobiMaps GlobalTheory.StdUnn.Model
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.UnitaryGroupMatrix
variable {D : D7} {n : ℕ}

theorem PositivityTheory.Rg.Rsw.L.UnitaryGroupMatrix.matG_ext {g h : G D n} (e : mat g = mat h) : g = h := by sorry
