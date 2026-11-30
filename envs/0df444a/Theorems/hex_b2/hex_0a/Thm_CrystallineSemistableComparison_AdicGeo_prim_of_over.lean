-- Prove2me | Theorems.hex_b2.hex_0a.Thm_CrystallineSemistableComparison_AdicGeo_prim_of_over
-- name    : CrystallineSemistableComparison.AdicGeo.prim_of_over
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:22:31.72773+00:00
-- url     : https://prove2.me/theorems/b20a845f-e94c-538e-98a7-6c7d40496131
-- title:
--   Adic Geo: prim of over
-- statement:
--   The Adic Geo construction uses the prim of over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PrimOfOver.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PrimOfOver.lean#L105-L113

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
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.AdicGeo.prim_of_over {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of Ω))
    (q : ℕ) [NeZero q] : Nonempty (GlobalTheory.EtC.Prim q Γ(Y, ⊤)) := by sorry
