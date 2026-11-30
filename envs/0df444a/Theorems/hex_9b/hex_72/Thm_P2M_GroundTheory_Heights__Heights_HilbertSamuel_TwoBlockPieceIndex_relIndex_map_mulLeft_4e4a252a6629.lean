-- Prove2me | Theorems.hex_9b.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_relIndex_map_mulLeft_4e4a252a6629
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_relIndex_map_mulLeft_4e4a252a6629
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:02.813701+00:00
-- url     : https://prove2.me/theorems/9b724e03-ae76-567b-bbb2-0b4c6c17ce08
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index rel Index map mul Left 4e4a252a6629: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index rel Index map mul
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index rel Index map mul Left 4e4a252a6629 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index rel Index map mul Left 4e4a252a6629 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockPieceIndex.lean#L157-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockPieceIndex.lean#L157-L165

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
omit [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_relIndex_map_mulLeft_4e4a252a6629 {γ : Ω} (hγ : γ ≠ 0) (A B : Submodule ℤ Ω) :
    (A.map (LinearMap.mulLeft ℤ γ)).toAddSubgroup.relIndex (B.map (LinearMap.mulLeft ℤ γ)).toAddSubgroup =
      A.toAddSubgroup.relIndex B.toAddSubgroup := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockPieceIndex».«relIndex_map_mulLeft» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_relIndex_map_mulLeft_4e4a252a6629
