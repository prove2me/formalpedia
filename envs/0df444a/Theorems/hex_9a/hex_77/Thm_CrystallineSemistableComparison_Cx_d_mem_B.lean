-- Prove2me | Theorems.hex_9a.hex_77.Thm_CrystallineSemistableComparison_Cx_d_mem_B
-- name    : CrystallineSemistableComparison.Cx.d_mem_B
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:53:23.899595+00:00
-- url     : https://prove2.me/theorems/9a77617e-e0cc-5caf-b4eb-d2ae9fefd2b8
-- title:
--   Cx: d mem B
-- statement:
--   The Cx construction uses the d mem B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/InstAddCommGroup.lean#L70-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/InstAddCommGroup.lean#L70-L70

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_1c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FaceFaceApply
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory
open GlobalTheory.CatH (face toLast)
universe w w' w'' v u v' u' v'' u''
open CrystallineSemistableComparison
attribute [instance] Cx.instAddCommGroup Cx.instModule
universe w₁ w₂ w₃
open CrystallineSemistableComparison.Cx
variable {R : Type} [CommRing R] (C : Cx.{w} R)
variable {C}

theorem CrystallineSemistableComparison.Cx.d_mem_B (n : ℕ) (y : C.X n) : C.d n y ∈ C.B (n + 1) := by sorry
