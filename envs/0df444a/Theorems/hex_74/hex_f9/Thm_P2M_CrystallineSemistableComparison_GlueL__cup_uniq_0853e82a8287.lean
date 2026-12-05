-- Prove2me | Theorems.hex_74.hex_f9.Thm_P2M_CrystallineSemistableComparison_GlueL__cup_uniq_0853e82a8287
-- name    : P2M_CrystallineSemistableComparison_GlueL__cup_uniq_0853e82a8287
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:42:48.246482+00:00
-- url     : https://prove2.me/theorems/74f9f86a-086d-5a84-b80c-a28c4c942f8d
-- title:
--   P2 M Crystalline Semistable Comparison Glue L  cup uniq 0853e82a8287: P2 M Crystalline Semistable Comparison Glue L  cup uniq 0853e82a8287
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue L  cup uniq 0853e82a8287 construction uses the P2 M Crystalline Semistable Comparison Glue L  cup uniq 0853e82a8287 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L38-L40

import Mathlib
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
import Theorems.hex_e8.hex_5d.Thm_CrystallineSemistableComparison_GlueLim_cup_uniq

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
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueL'
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (Amp : ∀ M : Model l K, E.LineData M.X → Prop)

theorem P2M_CrystallineSemistableComparison_GlueL__cup_uniq_0853e82a8287 {M : Model l K} (a : (dat Amp).Ch M) {i j : ℕ} (x : ((dat Amp).A a).N i) (y : ((dat Amp).A a).N j)
    (z z' : ((dat Amp).A a).N (i + j)) : ((dat Amp).A a).cup x y z → ((dat Amp).A a).cup x y z' → z = z' := by sorry

alias «CrystallineSemistableComparison».«GlueL'».«cup_uniq» := P2M_CrystallineSemistableComparison_GlueL__cup_uniq_0853e82a8287
