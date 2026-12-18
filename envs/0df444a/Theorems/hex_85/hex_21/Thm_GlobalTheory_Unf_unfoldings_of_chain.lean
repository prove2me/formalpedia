-- Prove2me | Theorems.hex_85.hex_21.Thm_GlobalTheory_Unf_unfoldings_of_chain
-- name    : GlobalTheory.Unf.unfoldings_of_chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:34:39.481755+00:00
-- url     : https://prove2.me/theorems/85211ffb-bbe2-583b-9022-ac483cb85a60
-- title:
--   Unf: unfoldings of chain
-- statement:
--   The Unf construction uses the unfoldings of chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingsOfChain.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingsOfChain.lean#L23-L28

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_31.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodThetaLiftUnfoldingStatement
import Definitions.hex_f1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodEvaluationUnfoldingOfWittDescentStatement
import Definitions.hex_e2.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiPeriodUnfoldingOfWittDescentStatement
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepEqTwoThetaColumnLiftsStatement
import Definitions.hex_1d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodDoubleStepUnfoldingOfDescentStatement
import Definitions.hex_01.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedThetaUnfoldingOfWeilDatumDescentStatement
import Definitions.hex_f9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftPeriodRankZeroFubiniCompactQuotientStatement
import Definitions.hex_9f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawThetaIdentityStatement
import Definitions.hex_da.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumDescendsToWittCoreStatement
import Definitions.hex_77.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingsOfChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf

theorem GlobalTheory.Unf.unfoldings_of_chain :
    ∀ D : D7, UnfBF D ∧ EvalBF D ∧ UnfFB D ∧ DoubleStep D ∧ LastLaw D ∧ IT D ∧ ContrLaw D ∧ SeeLast D := by sorry
