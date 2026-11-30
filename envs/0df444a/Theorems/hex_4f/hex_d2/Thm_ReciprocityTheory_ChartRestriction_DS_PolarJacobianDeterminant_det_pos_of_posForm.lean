-- Prove2me | Theorems.hex_4f.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_det_pos_of_posForm
-- name    : ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.det_pos_of_posForm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:55:52.320248+00:00
-- url     : https://prove2.me/theorems/4fd2b4f3-fbe2-5d41-a7f7-e463fa48b0b7
-- title:
--   Polar Jacobian Determinant: det pos of pos Form
-- statement:
--   The Polar Jacobian Determinant construction uses the det pos of pos Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPPos.lean#L17-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPPos.lean#L17-L53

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

theorem ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.det_pos_of_posForm {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hBs : ∀ v w, B v w = B w v)
    (hB : ∀ v, v ≠ 0 → 0 < B v v) (hT : ∀ v w, B v (T w) = B (T v) w)
    (hTp : ∀ v, v ≠ 0 → 0 < B v (T v)) : 0 < LinearMap.det T := by sorry
