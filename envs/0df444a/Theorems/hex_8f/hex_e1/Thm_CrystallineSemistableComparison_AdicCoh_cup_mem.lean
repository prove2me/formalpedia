-- Prove2me | Theorems.hex_8f.hex_e1.Thm_CrystallineSemistableComparison_AdicCoh_cup_mem
-- name    : CrystallineSemistableComparison.AdicCoh.cup_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:22:24.65348+00:00
-- url     : https://prove2.me/theorems/8fe1ddd4-3f68-5b4f-bcd0-bd8d7e4d9cc0
-- title:
--   Adic Coh: cup mem
-- statement:
--   The Adic Coh construction uses the cup mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/CupCastRight.lean#L89-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/CupCastRight.lean#L89-L95

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_b8.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupCastRight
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable (l : ℕ) [Fact l.Prime]

theorem CrystallineSemistableComparison.AdicCoh.cup_mem (hI : ZIn) (E : Spc) {n m i j n' i' : ℤ} (h1 : n + m = n') (h2 : i + j = i') (x : Hl l E n i) (y : Hl l E m j) :
    (fun k => ((cup (l ^ k) (x.1 k) (y.1 k)).cast h1 h2 : HtL l k E n' i')) ∈ HlSub l E n' i' := by sorry
