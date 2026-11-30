-- Prove2me | Theorems.hex_58.hex_09.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_prod_rowFac_868b68484615
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_prod_rowFac_868b68484615
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:41:23.232943+00:00
-- url     : https://prove2.me/theorems/5809f7ca-7ee1-5e7a-844c-247e887b6456
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZIdeal Eq Coord prod row Fac 868b68484615: P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZIdeal Eq Coord prod row Fac 868b68484615
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZIdeal Eq Coord prod row Fac 868b68484615 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZIdeal Eq Coord prod row Fac 868b68484615 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlZIdealEqCoord.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlZIdealEqCoord.lean#L34-L41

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_prod_rowFac_868b68484615 (τ : Ψ) (k : ℕ) : ∏ a : Fin (k + 1), rowFac Ψ N τ a = tVar Ψ N τ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlZIdealEqCoord».«prod_rowFac» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_prod_rowFac_868b68484615
