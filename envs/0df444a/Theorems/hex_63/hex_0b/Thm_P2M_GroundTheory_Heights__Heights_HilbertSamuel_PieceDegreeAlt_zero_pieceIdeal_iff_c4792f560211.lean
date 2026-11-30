-- Prove2me | Theorems.hex_63.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_zero_pieceIdeal_iff_c4792f560211
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_zero_pieceIdeal_iff_c4792f560211
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:23.925057+00:00
-- url     : https://prove2.me/theorems/630b0b74-c0b4-5e1b-9529-029b0415a612
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt zero piece Ideal iff c4792f560211: P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt zero piece Ideal iff c4792f56
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt zero piece Ideal iff c4792f560211 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt zero piece Ideal iff c4792f560211 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPieceDegree.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPieceDegree.lean#L31-L47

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
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_zero_pieceIdeal_iff_c4792f560211 (y : (Σ k, ι k) → Ω) (s : F →+* ℂ) (z : (Σ k, ι k) → ℂ) :
    (∀ f ∈ pieceIdeal y s, eval z f = 0) ↔
      (∀ f ∈ mCoordIdeal y, eval z (MvPolynomial.map (Int.castRingHom ℂ) f) = 0) ∧ LiesOver y s z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PieceDegreeAlt».«zero_pieceIdeal_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_zero_pieceIdeal_iff_c4792f560211
