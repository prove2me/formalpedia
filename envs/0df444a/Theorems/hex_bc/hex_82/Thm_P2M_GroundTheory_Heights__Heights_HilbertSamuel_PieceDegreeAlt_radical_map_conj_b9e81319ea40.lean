-- Prove2me | Theorems.hex_bc.hex_82.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_radical_map_conj_b9e81319ea40
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_radical_map_conj_b9e81319ea40
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:03:33.209486+00:00
-- url     : https://prove2.me/theorems/bc82d208-f8c7-5e2f-9407-c69d6cf65484
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt radical map conj b9e81319ea40: P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt radical map conj b9e81319ea40
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt radical map conj b9e81319ea40 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt radical map conj b9e81319ea40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPieceDegree.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPieceDegree.lean#L75-L80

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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_radical_map_conj_b9e81319ea40 (I : Ideal (MvPolynomial (Σ k, ι k) ℂ)) (τ : ℂ ≃+* ℂ) :
    (I.map (MvPolynomial.map (τ : ℂ →+* ℂ))).radical = I.radical.map (MvPolynomial.map (τ : ℂ →+* ℂ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PieceDegreeAlt».«radical_map_conj» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_radical_map_conj_b9e81319ea40
