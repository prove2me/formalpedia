-- Prove2me | Theorems.hex_6f.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_exists_ringEquiv_comp_944feab98c6f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_exists_ringEquiv_comp_944feab98c6f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:03:31.278521+00:00
-- url     : https://prove2.me/theorems/6f011e50-6197-52f4-815a-5bf02375d0c2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt exists ring Equiv comp 944feab98c6f: P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt exists ring Equiv comp 944f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt exists ring Equiv comp 944feab98c6f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Piece Degree Alt exists ring Equiv comp 944feab98c6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPieceDegree.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPieceDegree.lean#L82-L92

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_exists_ringEquiv_comp_944feab98c6f [NumberField F] (sg sg' : F →+* ℂ) :
    ∃ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp sg = sg' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PieceDegreeAlt».«exists_ringEquiv_comp» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_exists_ringEquiv_comp_944feab98c6f
