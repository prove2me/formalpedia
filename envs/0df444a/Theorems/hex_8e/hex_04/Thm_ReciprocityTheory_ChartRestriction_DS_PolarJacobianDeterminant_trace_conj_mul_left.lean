-- Prove2me | Theorems.hex_8e.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_trace_conj_mul_left
-- name    : ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.trace_conj_mul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:55:58.191342+00:00
-- url     : https://prove2.me/theorems/8e04a2e7-f71a-5b41-a334-0cf18e89396d
-- title:
--   Polar Jacobian Determinant: trace conj mul left
-- statement:
--   The Polar Jacobian Determinant construction uses the trace conj mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPPos.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPPos.lean#L62-L67

import Definitions.hex_ab.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HasDerivAtMexpCommAddBracket
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Definitions.hex_bd.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.trace_conj_mul_left (U S X : Matrix (Fin n) (Fin n) ℂ) :
    trace (Xᴴ * (U * S * Uᴴ)) = trace ((Uᴴ * X * U)ᴴ * S) := by sorry
