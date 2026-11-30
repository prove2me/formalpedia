-- Prove2me | Theorems.hex_cc.hex_55.Thm_CrystallineSemistableComparison_CupAbs_pull_one
-- name    : CrystallineSemistableComparison.CupAbs.pull_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:54.557445+00:00
-- url     : https://prove2.me/theorems/cc55faa3-8873-5b6f-a0b5-389aa7567400
-- title:
--   Cup Abs: pull one
-- statement:
--   The Cup Abs construction uses the pull one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/CupAbs.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/CupAbs.lean#L58-L62

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_68.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_CupAbs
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
open TensorProduct CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.CupAbs
universe w₁ w₂ w₃ u₁ u₂ u₃

theorem CrystallineSemistableComparison.CupAbs.pull_one {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u₁} [Category.{u₂} C]
    {C' : Type u₃} [Category.{w₃} C'] {A : C ⥤ CommAlgCat.{w₁} R} {A' : C' ⥤ CommAlgCat.{w₂} R'}
    (m : CH.Mor (CH.modF A) (CH.modF A') σ) (h1 : ∀ T, m.τ T (1 : A.obj (m.G.obj T)) = (1 : A'.obj T)) :
    m.pull 0 (CH.oneH A) = CH.oneH A' := by sorry
