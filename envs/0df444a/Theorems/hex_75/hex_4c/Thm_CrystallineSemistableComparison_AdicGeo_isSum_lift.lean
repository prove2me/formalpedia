-- Prove2me | Theorems.hex_75.hex_4c.Thm_CrystallineSemistableComparison_AdicGeo_isSum_lift
-- name    : CrystallineSemistableComparison.AdicGeo.isSum_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:30.078247+00:00
-- url     : https://prove2.me/theorems/754ce463-e181-51de-869d-7bed691fafe6
-- title:
--   Adic Geo: is Sum lift
-- statement:
--   The Adic Geo construction uses the is Sum lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PrimOfOver.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PrimOfOver.lean#L36-L47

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

theorem CrystallineSemistableComparison.AdicGeo.isSum_lift {X S Z : Scheme.{0}} {r : ℕ} {Y : Fin r → Scheme.{0}} (u : ∀ s, Y s ⟶ X) (f : X ⟶ S) (g : Z ⟶ S)
    (fY : ∀ s, Y s ⟶ S) (hf : ∀ s, u s ≫ f = fY s) (h : IsSum u) :
    IsSum (fun s => (pullback.lift (pullback.fst (fY s) g ≫ u s) (pullback.snd (fY s) g)
      (by rw [Category.assoc, hf, pullback.condition]) : pullback (fY s) g ⟶ pullback f g)) := by sorry
