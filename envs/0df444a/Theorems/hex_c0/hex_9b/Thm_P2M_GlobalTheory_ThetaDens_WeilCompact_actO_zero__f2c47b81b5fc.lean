-- Prove2me | Theorems.hex_c0.hex_9b.Thm_P2M_GlobalTheory_ThetaDens_WeilCompact_actO_zero__f2c47b81b5fc
-- name    : P2M_GlobalTheory_ThetaDens_WeilCompact_actO_zero__f2c47b81b5fc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:12:53.308485+00:00
-- url     : https://prove2.me/theorems/c09b8235-9388-5693-b5fe-fb96b3802b26
-- title:
--   P2 M Global Theory Theta Dens Weil Compact act O zero  f2c47b81b5fc: P2 M Global Theory Theta Dens Weil Compact act O zero  f2c47b81b5fc
-- statement:
--   The P2 M Global Theory Theta Dens Weil Compact act O zero  f2c47b81b5fc construction uses the P2 M Global Theory Theta Dens Weil Compact act O zero  f2c47b81b5fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsCommonLevelSobolevBoundWeilCompact.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsCommonLevelSobolevBoundWeilCompact.lean#L81-L83

import Mathlib
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
import Definitions.hex_36.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DRhoSumAndSobOLe
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_5d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCommonLevelSobolevBoundWeilCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec delta ThetaClause)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
open GlobalTheory.Size (sobO thetaLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ThetaDens
noncomputable section
open GlobalTheory GlobalTheory.ThetaDens GlobalTheory.ThetaDens.WeilCompact
variable {D : D7}

theorem P2M_GlobalTheory_ThetaDens_WeilCompact_actO_zero__f2c47b81b5fc {S T : HSp D} (g : GA D S) (h : GA D T) : Formalism.IndefR.Datum.actO S T g h 0 = 0 := by sorry

alias «GlobalTheory».«ThetaDens».«WeilCompact».«actO_zero'» := P2M_GlobalTheory_ThetaDens_WeilCompact_actO_zero__f2c47b81b5fc
