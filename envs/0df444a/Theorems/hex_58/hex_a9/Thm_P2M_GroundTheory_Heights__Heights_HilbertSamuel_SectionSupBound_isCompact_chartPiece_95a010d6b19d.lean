-- Prove2me | Theorems.hex_58.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSupBound_isCompact_chartPiece_95a010d6b19d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSupBound_isCompact_chartPiece_95a010d6b19d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:04.784581+00:00
-- url     : https://prove2.me/theorems/58a9cd63-4381-5e4a-9920-802bf3c0dbbc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Sup Bound is Compact chart Piece 95a010d6b19d: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Sup Bound is Compact chart Piece 95
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Sup Bound is Compact chart Piece 95a010d6b19d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Sup Bound is Compact chart Piece 95a010d6b19d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionSupBound.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionSupBound.lean#L19-L22

import Mathlib
import Definitions.hex_b2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionSupBound
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_03.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionSupBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionSupBound
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSupBound_isCompact_chartPiece_95a010d6b19d (c : ∀ k, ι k) : IsCompact (chartPiece c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionSupBound».«isCompact_chartPiece» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSupBound_isCompact_chartPiece_95a010d6b19d
