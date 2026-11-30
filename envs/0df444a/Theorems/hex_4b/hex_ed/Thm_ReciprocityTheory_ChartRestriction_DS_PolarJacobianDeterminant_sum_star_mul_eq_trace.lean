-- Prove2me | Theorems.hex_4b.hex_ed.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_sum_star_mul_eq_trace
-- name    : ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.sum_star_mul_eq_trace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:03:42.452053+00:00
-- url     : https://prove2.me/theorems/4bedccb2-9119-5b7a-91f5-45953b2b1041
-- title:
--   Polar Jacobian Determinant: sum star mul eq trace
-- statement:
--   The Polar Jacobian Determinant construction uses the sum star mul eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPPos.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPPos.lean#L57-L60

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

theorem ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.sum_star_mul_eq_trace (X Z : Matrix (Fin n) (Fin n) ℂ) :
    ∑ a, ∑ b, star (X a b) * Z a b = trace (Xᴴ * Z) := by sorry
