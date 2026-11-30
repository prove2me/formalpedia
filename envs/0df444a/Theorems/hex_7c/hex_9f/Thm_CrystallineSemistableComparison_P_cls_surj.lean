-- Prove2me | Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
-- name    : CrystallineSemistableComparison.P.cls_surj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:06:05.309276+00:00
-- url     : https://prove2.me/theorems/7c9f0111-43fb-5a54-bbaf-b476f19e8772
-- title:
--   P: cls surj
-- statement:
--   The P construction uses the cls surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MapHComp.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MapHComp.lean#L6-L12

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''

theorem CrystallineSemistableComparison.P.cls_surj : ∀ {R : Type} [CommRing R] (K : Cx.{w} R) (n : ℕ), (∀ x : K.H n, ∃ a ha, x = K.cls a ha) ∧ (∀ (a : K.X n) ha, K.cls a ha = 0 ↔ a ∈ K.B n) ∧ (∀ (a b : K.X n) ha hb, K.cls a ha = K.cls b hb ↔ a - b ∈ K.B n) ∧ (∀ (a b : K.X n) ha hb hab, K.cls (a + b) hab = K.cls a ha + K.cls b hb) ∧ (∀ (r : R) (a : K.X n) ha hb, K.cls (r • a) hb = r • K.cls a ha) := by sorry
