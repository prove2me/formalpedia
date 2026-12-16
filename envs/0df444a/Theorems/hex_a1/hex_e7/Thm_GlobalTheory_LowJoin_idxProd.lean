-- Prove2me | Theorems.hex_a1.hex_e7.Thm_GlobalTheory_LowJoin_idxProd
-- name    : GlobalTheory.LowJoin.idxProd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:51:31.015505+00:00
-- url     : https://prove2.me/theorems/a1e78b6c-8d8e-520e-9aa4-7cf83567d618
-- title:
--   Low Join: idx Prod
-- statement:
--   The Low Join construction uses the idx Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryCommutationValue.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueGeometryCommutationValue.lean#L35-L38

import Mathlib
import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Live
import Definitions.hex_6d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReadsLow
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_73.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousOfCond
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_e1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupChars
import Definitions.hex_bf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistIndexSetEqProdLocalRepresentatives
import Definitions.hex_2c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTupleAdelicDataStandardBasePointsStatement
import Definitions.hex_bb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPlaceGeometryExtensionCosetOrbitRepsStatement
import Definitions.hex_5b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsExtGeometryTupleOfRepresentativesStatement
import Definitions.hex_1a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompletionTwistDataChainColumnsStatement
import Definitions.hex_0b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistIndexDataRepresentativeDependsOnDoubleCosetStatement
import Definitions.hex_4d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistIndexSetEqProdLocalRepresentativesStatement
import Definitions.hex_a3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitDegreeOnePlaceEqExpStatement
import Definitions.hex_c6.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepInverseCharacterLocalComponentChainTameStatement
import Definitions.hex_8d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryCommutationValue
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_0d.hex_5a.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_idx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LowJoin
open GlobalTheory.TwBridge GlobalTheory.StepData GlobalTheory.SplitWeil
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {u : B.Word} {a : I.ι}

theorem GlobalTheory.LowJoin.idxProd (hI : I.Ok) (hT : I.IsTw) (a : I.ι) : IdxProd I.sel (I.tup a) (I.cst a) (I.idx a) := by sorry
