-- Prove2me | Theorems.hex_7b.hex_63.Thm_GlobalTheory_BigOn_Exp_TupLe_twLe
-- name    : GlobalTheory.BigOn.Exp.TupLe.twLe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:03:46.449046+00:00
-- url     : https://prove2.me/theorems/7b63f69b-005d-576f-8bc5-222b4412bd74
-- title:
--   Tup Le: tw Le
-- statement:
--   The Tup Le construction uses the tw Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistUpperBound.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistUpperBound.lean#L57-L65

import Mathlib
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatTranslateOfPrime
import Definitions.hex_55.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodBaseDataWeightEqLiftCoeffModuleWeight
import Definitions.hex_ef.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLinkOfWeightRowsStatement
import Definitions.hex_20.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLeftRestrictionGlobalStatement
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceBoundTupleStatement
import Definitions.hex_6d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientBoundTupleStatement
import Definitions.hex_3d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallBoundTupleStatement
import Definitions.hex_e6.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPolynomialLatticesStatement
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistUpperBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.ExportSeries
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.ConjTwist (BaseOf UnitOff ser)
open GlobalTheory.FlatVecSum (princ)
open GlobalTheory.IndefiniteRowSideFullHecke.ToricLatticeDenominators (FmExt eExt incl)
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.TupLe
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.BigOn.Exp.TupLe.twLe : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.RayClassFieldSt → TwAdm → TwChr → TwLe := by sorry
