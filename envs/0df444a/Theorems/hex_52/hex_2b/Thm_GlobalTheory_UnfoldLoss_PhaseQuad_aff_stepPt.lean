-- Prove2me | Theorems.hex_52.hex_2b.Thm_GlobalTheory_UnfoldLoss_PhaseQuad_aff_stepPt
-- name    : GlobalTheory.UnfoldLoss.PhaseQuad.aff_stepPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:32:43.607482+00:00
-- url     : https://prove2.me/theorems/522b6475-5231-514c-8bcf-5ac6805a5131
-- title:
--   Phase Quad: aff step Pt
-- statement:
--   The Phase Quad construction uses the aff step Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddCharNegUnfoldingPhaseMulUniformizerPowLattice.lean#L89-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddCharNegUnfoldingPhaseMulUniformizerPowLattice.lean#L89-L95

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFlatIntegrand
import Definitions.hex_af.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCosetOfIsTensor
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatIntegrandFlippedTensorLocallyConstantCompact
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralUnfoldingVariablesMemFieldRange
import Definitions.hex_9a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemVarLat
import Definitions.hex_6f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharNegUnfoldingPhaseMulUniformizerPowLattice
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RowTest GlobalTheory.SumSize GlobalTheory.RowClaim
open Formalism.DivisionValues (vw lw)
open MeasureTheory ValuativeRel GlobalTheory.UnfoldLoss
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.UnfoldLoss GlobalTheory.UnfoldLoss.PhaseQuad
open GlobalTheory.RootEx
variable {k : Type*} [Field k] {G : Grid k} (O : Subring k)

theorem GlobalTheory.UnfoldLoss.PhaseQuad.aff_stepPt (j : Fin (G.m - 1)) (x₀ : Matrix (Fin (topRank G (j + 1))) (Fin (topRank G j)) k) (r s) :
    Aff O (intVars O G) fun e : Vars G => stepPt x₀ (e j) r s := by sorry
