-- Prove2me | Theorems.hex_b3.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_scaleMap_flagMinor_7c43a6d12c99
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_scaleMap_flagMinor_7c43a6d12c99
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:41:17.554638+00:00
-- url     : https://prove2.me/theorems/b3bfadfd-4efd-5c96-9955-ec55fb914f98
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZIdeal Eq Coord scale Map flag Minor 7c43a6d12c99: P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZIdeal Eq Coord scale Map flag Minor
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZIdeal Eq Coord scale Map flag Minor 7c43a6d12c99 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZIdeal Eq Coord scale Map flag Minor 7c43a6d12c99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlZIdealEqCoord.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlZIdealEqCoord.lean#L52-L68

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_scaleMap_flagMinor_7c43a6d12c99 (τ : Ψ) (i : Fin (N - 1)) (S : PluckerBlocks N N i) :
    scaleMap Ψ N (flagMinor (IndefiniteRowSideFullHecke.LowerBoundFree.Nine.genT Ψ N τ) i S) =
      algebraMap (ConeRing Ψ N) (ConeFrac Ψ N)
        (C (yFl Ψ N ⟨(τ, i), ⟨S.1.orderEmbOfFin S.2, (S.1.orderEmbOfFin S.2).strictMono⟩⟩) * X (τ, i)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlZIdealEqCoord».«scaleMap_flagMinor» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_scaleMap_flagMinor_7c43a6d12c99
