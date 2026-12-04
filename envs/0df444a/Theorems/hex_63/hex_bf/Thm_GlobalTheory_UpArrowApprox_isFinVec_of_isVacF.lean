-- Prove2me | Theorems.hex_63.hex_bf.Thm_GlobalTheory_UpArrowApprox_isFinVec_of_isVacF
-- name    : GlobalTheory.UpArrowApprox.isFinVec_of_isVacF
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:54:13.99343+00:00
-- url     : https://prove2.me/theorems/63bf30a8-18b1-5ea9-b054-cf6f6922be6a
-- title:
--   Up Arrow Approx: is Fin Vec of is Vac F
-- statement:
--   The Up Arrow Approx construction uses the is Fin Vec of is Vac F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftDiagonalFunctionBound.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftDiagonalFunctionBound.lean#L30-L34

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_90.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjThetaKOMulIntegrableOn
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultTApplyRapidDec
import Definitions.hex_cc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftDiagonalFunctionBound
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.UpArrowApprox

theorem GlobalTheory.UpArrowApprox.isFinVec_of_isVacF {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : GlobalTheory.Grid.Node D}
    {f : WO S.V T.V → ℂ}
    (h : GlobalTheory.ChainFr.IsVacF ψ θ (GlobalTheory.PairLift.frSgn true (GlobalTheory.ChainFr.Fr.ofModel S.M)) (GlobalTheory.ChainFr.Fr.ofModel T.M) f) :
    GlobalTheory.Grid.IsFinVec ψ θ true S T f := by sorry
