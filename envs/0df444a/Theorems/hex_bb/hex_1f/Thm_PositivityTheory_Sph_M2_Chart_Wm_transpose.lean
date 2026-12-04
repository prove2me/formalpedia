-- Prove2me | Theorems.hex_bb.hex_1f.Thm_PositivityTheory_Sph_M2_Chart_Wm_transpose
-- name    : PositivityTheory.Sph.M2.Chart.Wm_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:02:07.336659+00:00
-- url     : https://prove2.me/theorems/bb1f431f-0f94-5e51-a72e-160f0dae9660
-- title:
--   Chart: Wm transpose
-- statement:
--   The Chart construction uses the Wm transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGLIff.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGLIff.lean#L15-L16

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
omit [Fintype β]

theorem PositivityTheory.Sph.M2.Chart.Wm_transpose : (Wm L β)ᵀ = Wm L β := by sorry
