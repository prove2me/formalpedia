-- Prove2me | Theorems.hex_87.hex_6e.Thm_PositivityTheory_Sph_M2_Chart_block_iff
-- name    : PositivityTheory.Sph.M2.Chart.block_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:02:08.713206+00:00
-- url     : https://prove2.me/theorems/876e7829-89ab-5456-8353-b0368dd652c7
-- title:
--   Chart: block iff
-- statement:
--   The Chart construction uses the block iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGLIff.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGLIff.lean#L59-L67

import Definitions.hex_1e.hex_70.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocModSt
import Definitions.hex_7d.hex_51.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasLoc
import Definitions.hex_9c.hex_71.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemIntGLIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.Chart
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal PositivityTheory.ThKH.Iwas
variable {L : Type} [Field L] {c : L →+* L} {β : Type} [Fintype β] [DecidableEq β]

theorem PositivityTheory.Sph.M2.Chart.block_iff {M : Matrix (β ⊕ β) (β ⊕ β) L} {T : Matrix β β L} (hT : IsUnit T.det) :
    (∃ t : Matrix β β L, M * fromRows T (0 : Matrix β β L) = fromRows T (0 : Matrix β β L) * t) ↔ M.toBlocks₂₁ = 0 := by sorry
