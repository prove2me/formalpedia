-- Prove2me | Theorems.hex_59.hex_9f.Thm_PositivityTheory_RgUd_Form_Asm_unipB_le_derUnip_one
-- name    : PositivityTheory.RgUd.Form.Asm.unipB_le_derUnip_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:43:41.126133+00:00
-- url     : https://prove2.me/theorems/599fa14e-11b3-5622-a516-cb89d4b865d3
-- title:
--   Asm: unip B le der Unip one
-- statement:
--   The Asm construction uses the unip B le der Unip one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnipotentBounds/UnipBLeDerUnipOne.lean#L132-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnipotentBounds/UnipBLeDerUnipOne.lean#L132-L143

import Definitions.hex_e6.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_StepForm
import Definitions.hex_6b.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnipotentBounds_UnipBLeDerUnipOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Form.Asm.unipB_le_derUnip_one (N : ℕ) : unipB k (Fin N) ≤ derUnip k N 1 := by sorry
