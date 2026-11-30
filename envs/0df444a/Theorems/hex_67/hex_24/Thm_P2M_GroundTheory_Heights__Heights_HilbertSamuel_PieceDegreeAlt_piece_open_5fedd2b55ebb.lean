-- Prove2me | Theorems.hex_67.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_piece_open_5fedd2b55ebb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_piece_open_5fedd2b55ebb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:04:04.316339+00:00
-- url     : https://prove2.me/theorems/67247506-4b9b-55ec-9638-1c56a7f3ab24
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt piece open 5fedd2b55ebb: P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt piece open 5fedd2b55ebb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt piece open 5fedd2b55ebb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt piece open 5fedd2b55ebb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPieceDegree.lean#L94-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPieceDegree.lean#L94-L113

import Mathlib
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_76.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceIntegral
import Definitions.hex_27.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConjIntNum
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_bc.hex_ce.Def_GroundTheory_GlobalFields_ComplexMultiplication_ExistsRingEquivExtendOfIsTranscendenceBasis
import Definitions.hex_98.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPieceDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PieceDegreeAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {F : Type} [Field F] [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_piece_open_5fedd2b55ebb [NumberField F] {y : (Σ k, ι k) → Ω}
    (hex : ∀ z ∈ mcPts (mCoordIdeal y), ∃! s : F →+* ℂ, LiesOver y s z) (s : F →+* ℂ) :
    ∀ z ∈ mcPts (mCoordIdeal y), (∀ f ∈ pieceIdeal y s, eval z f = 0) →
      ∀ᶠ z' in 𝓝 z, z' ∈ mcPts (mCoordIdeal y) → ∀ f ∈ pieceIdeal y s, eval z' f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PieceDegreeAlt».«piece_open» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_piece_open_5fedd2b55ebb
