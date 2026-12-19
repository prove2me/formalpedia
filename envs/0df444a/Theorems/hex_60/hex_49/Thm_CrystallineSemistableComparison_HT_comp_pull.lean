-- Prove2me | Theorems.hex_60.hex_49.Thm_CrystallineSemistableComparison_HT_comp_pull
-- name    : CrystallineSemistableComparison.HT.comp_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:44:53.813218+00:00
-- url     : https://prove2.me/theorems/6049e00a-1aaf-5237-a782-91a847fd6519
-- title:
--   HT: comp pull
-- statement:
--   The HT construction uses the comp pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/RedPullPd.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/RedPullPd.lean#L116-L118

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {M N : Model l K} {r r' j : ℕ}

theorem CrystallineSemistableComparison.HT.comp_pull (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) {x : Fam N r j} (hx : Comp x) : Comp (pullS u hu x) := by sorry
