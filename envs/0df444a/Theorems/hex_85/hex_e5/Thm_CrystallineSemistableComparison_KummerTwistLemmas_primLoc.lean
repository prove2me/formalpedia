-- Prove2me | Theorems.hex_85.hex_e5.Thm_CrystallineSemistableComparison_KummerTwistLemmas_primLoc
-- name    : CrystallineSemistableComparison.KummerTwistLemmas.primLoc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:41.939509+00:00
-- url     : https://prove2.me/theorems/85e5fb78-8fc1-53c8-8086-7e6354c5be74
-- title:
--   Kummer Twist Lemmas: prim Loc
-- statement:
--   The Kummer Twist Lemmas construction uses the prim Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/ComapSurjOfLift.lean#L98-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/ComapSurjOfLift.lean#L98-L142

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d7.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ComapSurjOfLift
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
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
open CrystallineSemistableComparison CrystallineSemistableComparison.KummerTwistLemmas
open GlobalTheory.EtC

theorem CrystallineSemistableComparison.KummerTwistLemmas.primLoc (U : Scheme.{0}) (m : ℕ) [NeZero m] (hm : IsUnit (m : Γ(U, ⊤))) :
    Loc U fun V _ => Nonempty (Prim m Γ(V, ⊤)) := by sorry
