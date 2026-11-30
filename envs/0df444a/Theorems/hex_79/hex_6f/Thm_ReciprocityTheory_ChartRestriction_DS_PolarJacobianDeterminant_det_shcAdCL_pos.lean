-- Prove2me | Theorems.hex_79.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_det_shcAdCL_pos
-- name    : ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.det_shcAdCL_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:55:58.991006+00:00
-- url     : https://prove2.me/theorems/796fba1a-9307-53bb-9ea5-2053ee96b55a
-- title:
--   Polar Jacobian Determinant: det shc Ad CL pos
-- statement:
--   The Polar Jacobian Determinant construction uses the det shc Ad CL pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPPos.lean#L418-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPPos.lean#L418-L431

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
variable {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.det_shcAdCL_pos (y : PCoord ε → ℂ) : 0 < LinearMap.det (shcAdCL y) := by sorry
