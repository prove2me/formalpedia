-- Prove2me | Theorems.hex_a2.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_prod_pow_mem_pow_d9343d558859
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_prod_pow_mem_pow_d9343d558859
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:26:18.302619+00:00
-- url     : https://prove2.me/theorems/a2f4dc59-3a43-53f0-9027-818ae82114ab
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index prod pow mem pow d9343d558859: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index prod pow mem pow d9343d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index prod pow mem pow d9343d558859 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Piece Index prod pow mem pow d9343d558859 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockPieceIndex.lean#L168-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockPieceIndex.lean#L168-L177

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
omit [CharZero Ω] [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_prod_pow_mem_pow_d9343d558859 {L : Submodule ℤ Ω} {v : κ → Ω} (hv : ∀ i, v i ∈ L) (n : κ → ℕ) (s : Finset κ) :
    ∏ i ∈ s, v i ^ n i ∈ L ^ (∑ i ∈ s, n i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockPieceIndex».«prod_pow_mem_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_prod_pow_mem_pow_d9343d558859
