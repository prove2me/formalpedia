-- Prove2me | Theorems.hex_72.hex_0f.Thm_Formalism_MainNotions_S_Pv_DegI_degree_L2_of_decay
-- name    : Formalism.MainNotions.S.Pv.DegI.degree_L2_of_decay
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:40:00.004139+00:00
-- url     : https://prove2.me/theorems/720ff43b-7b99-5503-a25a-0899609b5ab8
-- title:
--   Deg I: degree L2 of decay
-- statement:
--   The Deg I construction uses the degree L2 of decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/DegIUp.lean#L57-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/DegIUp.lean#L57-L107

import Definitions.hex_9e.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MemLpFrobCoef
import Definitions.hex_d2.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_DegIUp
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.DegI
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.MainNotions.BridgeLemma₂ Formalism.MainNotions.PlaceDegreeData MeasureTheory
open scoped InnerProductSpace ENNReal
variable [Fact Formalism.MainNotions.BridgeCPX.HCMultDSG] [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOneG]

theorem Formalism.MainNotions.S.Pv.DegI.degree_L2_of_decay (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn : ℝ) (hCL : 1 ≤ Cl * large₂.sc.L)
    (hm : 2 * max Cn 0 + 8 ≤ (D.R.m : ℝ)) (h30 : PlaceDegreeData.DiscreteSeriesDecayBound D) : DegreeL2RangeHypothesis D large₂ C' Cl Cg cb Cu cT CT C0 Cn := by sorry
