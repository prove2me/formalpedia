-- Prove2me | Theorems.hex_84.hex_57.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_tVar_ne_zero_13978a92df52
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_tVar_ne_zero_13978a92df52
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:41:19.211134+00:00
-- url     : https://prove2.me/theorems/845717fd-2c1c-5e3d-a0d7-5aa136744fd4
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZIdeal Eq Coord t Var ne zero 13978a92df52: P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZIdeal Eq Coord t Var ne zero 13978a92df52
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZIdeal Eq Coord t Var ne zero 13978a92df52 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZIdeal Eq Coord t Var ne zero 13978a92df52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlZIdealEqCoord.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlZIdealEqCoord.lean#L26-L30

import Mathlib
import Definitions.hex_1c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZIdealEqCoord
import Definitions.hex_7e.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlZIdealEqCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlZIdealEqCoord
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
omit [Fintype Ψ] [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_tVar_ne_zero_13978a92df52 (τ : Ψ) (k : ℕ) : tVar Ψ N τ k ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlZIdealEqCoord».«tVar_ne_zero» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_tVar_ne_zero_13978a92df52
