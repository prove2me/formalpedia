-- Prove2me | Theorems.hex_c4.hex_57.Thm_Formalism_MainNotions_S_Pv_Mom_lowKOneAt_of_mult
-- name    : Formalism.MainNotions.S.Pv.Mom.lowKOneAt_of_mult
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:04:09.67319+00:00
-- url     : https://prove2.me/theorems/c4579ead-aca7-533d-9f62-43ec7a945bdc
-- title:
--   Mom: low KOne At of mult
-- statement:
--   The Mom construction uses the low KOne At of mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomMain.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomMain.lean#L32-L34

import Definitions.hex_ff.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FamilyMomentBoundOfHypotheses
import Definitions.hex_7f.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomInt2
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_ce.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomMain
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open NumberField Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.MainNotions.LowestKTypeMultiplicity
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.S.Pv.Mom.lowKOneAt_of_mult (h : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne) (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn : ℝ) :
    LowKOneAt D large₂ C' Cl Cg cb Cu cT CT C0 Cn := by sorry
