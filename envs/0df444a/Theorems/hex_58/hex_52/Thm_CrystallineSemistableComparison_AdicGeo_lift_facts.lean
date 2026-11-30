-- Prove2me | Theorems.hex_58.hex_52.Thm_CrystallineSemistableComparison_AdicGeo_lift_facts
-- name    : CrystallineSemistableComparison.AdicGeo.lift_facts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:36.184783+00:00
-- url     : https://prove2.me/theorems/58520039-a0a9-5187-93cd-5e51822368f7
-- title:
--   Adic Geo: lift facts
-- statement:
--   The Adic Geo construction uses the lift facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PrimOfOver.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PrimOfOver.lean#L13-L34

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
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
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicGeo

theorem CrystallineSemistableComparison.AdicGeo.lift_facts {X S Z Y : Scheme.{0}} (u : Y ⟶ X) (f : X ⟶ S) (g : Z ⟶ S) (fY : Y ⟶ S) (hf : u ≫ f = fY) :
    (IsOpenImmersion u → IsOpenImmersion (pullback.lift (pullback.fst fY g ≫ u) (pullback.snd fY g)
      (by rw [Category.assoc, hf, pullback.condition]) : pullback fY g ⟶ pullback f g)) ∧
    Set.range (pullback.lift (pullback.fst fY g ≫ u) (pullback.snd fY g)
      (by rw [Category.assoc, hf, pullback.condition]) : pullback fY g ⟶ pullback f g) =
      pullback.fst f g ⁻¹' Set.range u := by sorry
