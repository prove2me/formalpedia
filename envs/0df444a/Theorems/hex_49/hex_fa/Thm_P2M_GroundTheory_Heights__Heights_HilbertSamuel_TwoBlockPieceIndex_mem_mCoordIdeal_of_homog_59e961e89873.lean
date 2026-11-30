-- Prove2me | Theorems.hex_49.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_mem_mCoordIdeal_of_homog_59e961e89873
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_mem_mCoordIdeal_of_homog_59e961e89873
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:28:39.038727+00:00
-- url     : https://prove2.me/theorems/49fa2641-d5a5-53c7-99f5-01b1d40bab1e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index mem m Coord Ideal of homog 59e961e89873: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index mem m Coord I
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index mem m Coord Ideal of homog 59e961e89873 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index mem m Coord Ideal of homog 59e961e89873 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockPieceIndex.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockPieceIndex.lean#L62-L65

import Mathlib
import Definitions.hex_1c.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockPieceIndex
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_06.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionModuleEqSpanPow
import Definitions.hex_95.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockPieceIndex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_mem_mCoordIdeal_of_homog_59e961e89873 (y : (Σ k, ι k) → Ω) {f : MRing ι} {d : K → ℕ} (hf : IsMultiHomog f d)
    (h0 : aeval y f = 0) : f ∈ mCoordIdeal y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockPieceIndex».«mem_mCoordIdeal_of_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_mem_mCoordIdeal_of_homog_59e961e89873
