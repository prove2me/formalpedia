-- Prove2me | Theorems.hex_d6.hex_d4.Thm_PositivityTheory_RgUd_Form_U_Shell_psd_left_zero
-- name    : PositivityTheory.RgUd.Form.U.Shell.psd_left_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:46.392448+00:00
-- url     : https://prove2.me/theorems/d6d42287-cf09-528b-b058-93bb5c0b7549
-- title:
--   Shell: psd left zero
-- statement:
--   The Shell construction uses the psd left zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/PsdLeftZero.lean#L13-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/PositiveShells/PsdLeftZero.lean#L13-L39

import Definitions.hex_d0.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ExistsMemBall
import Definitions.hex_6e.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_PsdLeftZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Form.U.Shell.psd_left_zero {V : Type} [AddCommGroup V] [Module ℂ V] {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hB : IsPsd B) {x : V}
    (hx : B x x = 0) (y : V) : B x y = 0 := by sorry
