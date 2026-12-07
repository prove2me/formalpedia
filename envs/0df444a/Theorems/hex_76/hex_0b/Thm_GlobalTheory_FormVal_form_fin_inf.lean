-- Prove2me | Theorems.hex_76.hex_0b.Thm_GlobalTheory_FormVal_form_fin_inf
-- name    : GlobalTheory.FormVal.form_fin_inf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:45:45.634554+00:00
-- url     : https://prove2.me/theorems/760bdf9d-6084-5f87-a4af-294daef7f3ab
-- title:
--   Form Val: form fin inf
-- statement:
--   The Form Val construction uses the form fin inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteInfiniteFormBounds.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteInfiniteFormBounds.lean#L56-L57

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGoodFormValuesMemScaledDualWeylLattice
import Definitions.hex_61.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseTupleGoodFormValuesBoundedByClassSum
import Definitions.hex_1a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLevelQuotientGroupLeProdAbsNormPowSq
import Definitions.hex_7a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCAnd
import Definitions.hex_88.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfiniteFormBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FormVal

theorem GlobalTheory.FormVal.form_fin_inf : GlobalTheory.FunPr.Hypotheses₂ → FinFormK ∧ InfFormK := by sorry
