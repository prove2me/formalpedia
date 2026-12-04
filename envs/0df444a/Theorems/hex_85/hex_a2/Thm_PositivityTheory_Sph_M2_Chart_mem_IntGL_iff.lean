-- Prove2me | Theorems.hex_85.hex_a2.Thm_PositivityTheory_Sph_M2_Chart_mem_IntGL_iff
-- name    : PositivityTheory.Sph.M2.Chart.mem_IntGL_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:02:19.308751+00:00
-- url     : https://prove2.me/theorems/85a28f16-75b9-5ef6-b1c0-dcbceefcd14d
-- title:
--   Chart: mem Int GL iff
-- statement:
--   The Chart construction uses the mem Int GL iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGLIff.lean#L107-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGLIff.lean#L107-L119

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
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {c : L →+* L} {m : ℕ}

theorem PositivityTheory.Sph.M2.Chart.mem_IntGL_iff {g : GL (Fin m ⊕ Fin m) L} :
    g ∈ IntGL L m ↔ (∀ i j, Valued.v (g.val i j) ≤ 1) ∧ ∀ i j, Valued.v ((g⁻¹).val i j) ≤ 1 := by sorry
