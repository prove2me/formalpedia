-- Prove2me | Theorems.hex_d3.hex_cf.Thm_PositivityTheory_RgUd_Form_Asm_twKer_eq_bot
-- name    : PositivityTheory.RgUd.Form.Asm.twKer_eq_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:43:48.956488+00:00
-- url     : https://prove2.me/theorems/d3cfe94b-6dec-5e5a-9b02-9c8c44fd530c
-- title:
--   Asm: tw Ker eq bot
-- statement:
--   The Asm construction uses the tw Ker eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnipotentBounds/UnipBLeDerUnipOne.lean#L107-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnipotentBounds/UnipBLeDerUnipOne.lean#L107-L113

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

theorem PositivityTheory.RgUd.Form.Asm.twKer_eq_bot {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (H : Subgroup G) (χ : H →* ℂˣ) (hH : ∀ n : H, (n : G) = 1) : twKer ρ H χ = ⊥ := by sorry
