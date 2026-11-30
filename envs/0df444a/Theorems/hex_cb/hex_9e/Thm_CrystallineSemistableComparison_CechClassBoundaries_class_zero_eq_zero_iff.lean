-- Prove2me | Theorems.hex_cb.hex_9e.Thm_CrystallineSemistableComparison_CechClassBoundaries_class_zero_eq_zero_iff
-- name    : CrystallineSemistableComparison.CechClassBoundaries.class_zero_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:08:21.03105+00:00
-- url     : https://prove2.me/theorems/cb9e19c4-631d-57f6-8be5-c135b774a572
-- title:
--   Cech Class Boundaries: class zero eq zero iff
-- statement:
--   The Cech Class Boundaries construction uses the class zero eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L44-L45

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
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
open CrystallineSemistableComparison CrystallineSemistableComparison.CechClassBoundaries
variable {R : Type} [CommRing R]

theorem CrystallineSemistableComparison.CechClassBoundaries.class_zero_eq_zero_iff {K : Cx.{w} R} (a : K.X 0) (ha : K.d 0 a = 0) : K.cls a ha = 0 ↔ a = 0 := by sorry
