-- Prove2me | Theorems.hex_8f.hex_9b.Thm_P2M_PositivityTheory_RgUd_T_Nil_BasePf_isOpen_ball__0b73327d5ce6
-- name    : P2M_PositivityTheory_RgUd_T_Nil_BasePf_isOpen_ball__0b73327d5ce6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:08.520222+00:00
-- url     : https://prove2.me/theorems/8f9b2767-0e27-5157-a881-f92585d22521
-- title:
--   P2 M Positivity Theory Rg Ud T Nil Base Pf is Open ball  0b73327d5ce6: P2 M Positivity Theory Rg Ud T Nil Base Pf is Open ball  0b73327d5ce6
-- statement:
--   The P2 M Positivity Theory Rg Ud T Nil Base Pf is Open ball  0b73327d5ce6 construction uses the P2 M Positivity Theory Rg Ud T Nil Base Pf is Open ball  0b73327d5ce6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/BaseOrbits/IsOpenCball1.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/BaseOrbits/IsOpenCball1.lean#L14-L22

import Definitions.hex_07.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_IntOfSm
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_e8.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_IsOpenCball1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.BasePf
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem P2M_PositivityTheory_RgUd_T_Nil_BasePf_isOpen_ball__0b73327d5ce6 (γ : (ValueGroupWithZero k)ˣ) : IsOpen {x : k | valuation k x < γ} := by sorry

alias «PositivityTheory».«RgUd».«T».«Nil».«BasePf».«isOpen_ball'» := P2M_PositivityTheory_RgUd_T_Nil_BasePf_isOpen_ball__0b73327d5ce6
