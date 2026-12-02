-- Prove2me | Theorems.hex_a9.hex_d0.Thm_P2M_CrystallineSemistableComparison_TwSec_loc_bind__654a44ef6e43
-- name    : P2M_CrystallineSemistableComparison_TwSec_loc_bind__654a44ef6e43
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:36:59.087157+00:00
-- url     : https://prove2.me/theorems/a9d0ab6f-1c0e-555f-a4ca-989a0d5a8456
-- title:
--   P2 M Crystalline Semistable Comparison Tw Sec loc bind  654a44ef6e43: P2 M Crystalline Semistable Comparison Tw Sec loc bind  654a44ef6e43
-- statement:
--   The P2 M Crystalline Semistable Comparison Tw Sec loc bind  654a44ef6e43 construction uses the P2 M Crystalline Semistable Comparison Tw Sec loc bind  654a44ef6e43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/LocBind.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/LocBind.lean#L21-L28

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_IsKumCoc
import Definitions.hex_01.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_LocBind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open CrystallineSemistableComparison CrystallineSemistableComparison.TwSec
open GlobalTheory.EtC

theorem P2M_CrystallineSemistableComparison_TwSec_loc_bind__654a44ef6e43 {U : Scheme.{0}} {P P' : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : Loc U P)
    (h' : ∀ (V : Scheme.{0}) (g : V ⟶ U), P V g → Loc V fun W k => P' W (k ≫ g)) : Loc U P' := by sorry

alias «CrystallineSemistableComparison».«TwSec».«loc_bind'» := P2M_CrystallineSemistableComparison_TwSec_loc_bind__654a44ef6e43
