-- Prove2me | Theorems.hex_92.hex_11.Thm_P2M_CrystallineSemistableComparison_GlueL__one_uniq_ff75df8aeb18
-- name    : P2M_CrystallineSemistableComparison_GlueL__one_uniq_ff75df8aeb18
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:43:09.591026+00:00
-- url     : https://prove2.me/theorems/9211257e-648d-5f4b-9763-f2275112002c
-- title:
--   P2 M Crystalline Semistable Comparison Glue L  one uniq ff75df8aeb18: P2 M Crystalline Semistable Comparison Glue L  one uniq ff75df8aeb18
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue L  one uniq ff75df8aeb18 construction uses the P2 M Crystalline Semistable Comparison Glue L  one uniq ff75df8aeb18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L34-L36

import Mathlib
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
import Theorems.hex_52.hex_26.Thm_CrystallineSemistableComparison_GlueLim_one_uniq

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

theorem P2M_CrystallineSemistableComparison_GlueL__one_uniq_ff75df8aeb18 {M : Model l K} (a : (dat Amp).Ch M) (x y : ((dat Amp).A a).N 0) :
    ((dat Amp).A a).one x → ((dat Amp).A a).one y → x = y := by sorry

alias «CrystallineSemistableComparison».«GlueL'».«one_uniq» := P2M_CrystallineSemistableComparison_GlueL__one_uniq_ff75df8aeb18
