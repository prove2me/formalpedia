-- Prove2me | Theorems.hex_87.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_evPiece_pair_075748e3dbfb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_evPiece_pair_075748e3dbfb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:25:33.720142+00:00
-- url     : https://prove2.me/theorems/87fcbe7d-4ead-5e0d-9031-0ebe5f9c0d56
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index ev Piece pair 075748e3dbfb: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index ev Piece pair 075748e3dbfb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index ev Piece pair 075748e3dbfb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index ev Piece pair 075748e3dbfb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockPieceIndex.lean#L179-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockPieceIndex.lean#L179-L210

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
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_evPiece_pair_075748e3dbfb (x x' : Ix κ → Ω) (a b : ℕ) :
    evPiece (pair x x') ![a, b] = sec ℤ x a * sec ℤ x' b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockPieceIndex».«evPiece_pair» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_evPiece_pair_075748e3dbfb
