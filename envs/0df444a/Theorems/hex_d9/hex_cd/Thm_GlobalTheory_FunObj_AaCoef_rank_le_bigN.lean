-- Prove2me | Theorems.hex_d9.hex_cd.Thm_GlobalTheory_FunObj_AaCoef_rank_le_bigN
-- name    : GlobalTheory.FunObj.AaCoef.rank_le_bigN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:59:11.140083+00:00
-- url     : https://prove2.me/theorems/d9cdd1a7-fe98-5db9-b541-db0089f73b22
-- title:
--   Aa Coef: rank le big N
-- statement:
--   The Aa Coef construction uses the rank le big N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingTermCoefEqResidueCardZpow.lean#L118-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingTermCoefEqResidueCardZpow.lean#L118-L123

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_48.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseUnipotentVolumeConjDiagonalUnitsGLMulStatement
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseUnipotentVolumeConjDiagonalEqStatement
import Definitions.hex_7e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingTermCoefEqResidueCardZpow
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.AaCoef
open GlobalTheory.FunObj GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx
variable {D : D7}

theorem GlobalTheory.FunObj.AaCoef.rank_le_bigN (w : Pl D.host.E) {j : ℕ} (hj : j < D.R.m) :
    (bareGrid w).rank ((bareGrid w).m, j) ≤ bigN D := by sorry
