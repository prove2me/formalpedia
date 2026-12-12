-- Prove2me | Theorems.hex_8a.hex_aa.Thm_P2M_GlobalTheory_BotFormula_ClassSumMonotone_gbig_and__01a66d537d22
-- name    : P2M_GlobalTheory_BotFormula_ClassSumMonotone_gbig_and__01a66d537d22
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:43:59.552218+00:00
-- url     : https://prove2.me/theorems/8aaaa1dd-6917-50d9-9799-c72b0609707c
-- title:
--   P2 M Global Theory Bot Formula Class Sum Monotone gbig and  01a66d537d22: P2 M Global Theory Bot Formula Class Sum Monotone gbig and  01a66d537d22
-- statement:
--   The P2 M Global Theory Bot Formula Class Sum Monotone gbig and  01a66d537d22 construction uses the P2 M Global Theory Bot Formula Class Sum Monotone gbig and  01a66d537d22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleExistsNonzero.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleExistsNonzero.lean#L31-L39

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinPt
import Definitions.hex_64.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFundamentalDomainEqVolMulClassSumStatement
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleThetaKernelLeftRationalInvarStatement
import Definitions.hex_d1.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleThetaEvalStatement
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTrianglePairCompare
import Definitions.hex_1d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleExistsNonzero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.BotFormula GlobalTheory.BotFormula.ClassSumMonotone
open GlobalTheory.SqTop

theorem P2M_GlobalTheory_BotFormula_ClassSumMonotone_gbig_and__01a66d537d22 {Q Q' : GP} (h : GBig Q) (h' : GBig Q') : GBig fun G μ₀ C x b => Q G μ₀ C x b ∧ Q' G μ₀ C x b := by sorry

alias «GlobalTheory».«BotFormula».«ClassSumMonotone».«gbig_and'» := P2M_GlobalTheory_BotFormula_ClassSumMonotone_gbig_and__01a66d537d22
