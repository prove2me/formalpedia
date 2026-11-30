-- Prove2me | Theorems.hex_8b.hex_a7.Thm_CrystallineSemistableComparison_AdicCoh_cast_smul
-- name    : CrystallineSemistableComparison.AdicCoh.cast_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:22:19.742004+00:00
-- url     : https://prove2.me/theorems/8ba7574f-30fb-5348-aacc-7351db8dabbb
-- title:
--   Adic Coh: cast smul
-- statement:
--   The Adic Coh construction uses the cast smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/CupCastRight.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/CupCastRight.lean#L29-L31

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
variable {q : ℕ} {E : Spc}

theorem CrystallineSemistableComparison.AdicCoh.cast_smul {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') (c : ℤ) (x : Ht q E n i) :
    (c • x).cast h1 h2 = c • x.cast h1 h2 := by sorry
