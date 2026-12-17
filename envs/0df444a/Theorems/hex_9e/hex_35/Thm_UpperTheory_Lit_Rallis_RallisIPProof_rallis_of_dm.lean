-- Prove2me | Theorems.hex_9e.hex_35.Thm_UpperTheory_Lit_Rallis_RallisIPProof_rallis_of_dm
-- name    : UpperTheory.Lit.Rallis.RallisIPProof.rallis_of_dm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:19:43.30433+00:00
-- url     : https://prove2.me/theorems/9e355d12-2a07-55ce-ab2b-4050bfaa56d6
-- title:
--   Rallis IPProof: rallis of dm
-- statement:
--   The Rallis IPProof construction uses the rallis of dm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/RallisDM.lean#L24-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/RallisDM.lean#L24-L110

import Definitions.hex_9b.hex_9b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_GraphRelationExtendsFromFockVectorsToKFinite
import Definitions.hex_93.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinResidues_AnisotropicGlobalForms_DmOfHyp
import Definitions.hex_f2.hex_67.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_RallisDM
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
open GlobalTheory.Cusp
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Rallis UpperTheory.Lit.Rallis.RallisIPProof
open GlobalTheory

theorem UpperTheory.Lit.Rallis.RallisIPProof.rallis_of_dm : ResidueKilled.DM → GlobalTheory.Published.SiegelWeilUnitaryConvergent →
    GlobalTheory.Published.WeilThetaConvergence → GlobalTheory.Published.RallisInnerProductConvergent := by sorry
