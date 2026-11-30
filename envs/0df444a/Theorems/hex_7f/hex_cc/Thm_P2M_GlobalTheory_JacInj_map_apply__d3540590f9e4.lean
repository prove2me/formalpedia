-- Prove2me | Theorems.hex_7f.hex_cc.Thm_P2M_GlobalTheory_JacInj_map_apply__d3540590f9e4
-- name    : P2M_GlobalTheory_JacInj_map_apply__d3540590f9e4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:32:02.927024+00:00
-- url     : https://prove2.me/theorems/7fcc2c43-ebd4-5a4e-bd99-16d1efeca08d
-- title:
--   P2 M Global Theory Jac Inj map apply  d3540590f9e4: P2 M Global Theory Jac Inj map apply  d3540590f9e4
-- statement:
--   The P2 M Global Theory Jac Inj map apply  d3540590f9e4 construction uses the P2 M Global Theory Jac Inj map apply  d3540590f9e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacquetModuleMapInjectiveOfInjective.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacquetModuleMapInjectiveOfInjective.lean#L16-L18

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents GlobalTheory.IwahoriInj ValuativeRel
open GlobalTheory GlobalTheory.JacInj
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π₁ : Representation ℂ G V} {π : Representation ℂ G W}

theorem P2M_GlobalTheory_JacInj_map_apply__d3540590f9e4 (f : π₁.IntertwiningMap π) (g : G) (v : V) : f (π₁ g v) = π g (f v) := by sorry

alias «GlobalTheory».«JacInj».«map_apply'» := P2M_GlobalTheory_JacInj_map_apply__d3540590f9e4
