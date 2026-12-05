-- Prove2me | Theorems.hex_6f.hex_bb.Thm_P2M_CrystallineSemistableComparison_GlueL__bil_534ea588b01d
-- name    : P2M_CrystallineSemistableComparison_GlueL__bil_534ea588b01d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:42:23.896128+00:00
-- url     : https://prove2.me/theorems/6fbb6e36-d225-5907-aba5-84ed2264549c
-- title:
--   P2 M Crystalline Semistable Comparison Glue L  bil 534ea588b01d: P2 M Crystalline Semistable Comparison Glue L  bil 534ea588b01d
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue L  bil 534ea588b01d construction uses the P2 M Crystalline Semistable Comparison Glue L  bil 534ea588b01d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L42-L44

import Mathlib
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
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

theorem P2M_CrystallineSemistableComparison_GlueL__bil_534ea588b01d (M : Model l K) (n i j : ℕ) : ∃ b : (M.MS i).M n →ₗ[Acris l] (M.MS j).M n →ₗ[Acris l] (M.MS (i + j)).M n,
    ∀ x y, b x y = (CH.mulP (AcrEl M.P n)).cup rfl x y := by sorry

alias «CrystallineSemistableComparison».«GlueL'».«bil» := P2M_CrystallineSemistableComparison_GlueL__bil_534ea588b01d
