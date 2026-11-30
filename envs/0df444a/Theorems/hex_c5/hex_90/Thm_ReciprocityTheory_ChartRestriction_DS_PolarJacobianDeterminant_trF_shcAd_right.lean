-- Prove2me | Theorems.hex_c5.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_trF_shcAd_right
-- name    : ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.trF_shcAd_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:10:59.596074+00:00
-- url     : https://prove2.me/theorems/c590415a-97fb-548f-b3d0-40e7cca6dae8
-- title:
--   Polar Jacobian Determinant: tr F shc Ad right
-- statement:
--   The Polar Jacobian Determinant construction uses the tr F shc Ad right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPPos.lean#L106-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPPos.lean#L106-L114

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
variable {ε : Fin n → Bool} (y : PCoord ε → ℂ)

theorem ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.trF_shcAd_right (X Z : Matrix (Fin n) (Fin n) ℂ) :
    trF X (shcAd y Z) = (∑ i, ∑ j, ((shc (pev y i - pev y j) : ℝ) : ℂ) *
      (star (((Uy y)ᴴ * X * Uy y) i j) * ((Uy y)ᴴ * Z * Uy y) i j)).re := by sorry
