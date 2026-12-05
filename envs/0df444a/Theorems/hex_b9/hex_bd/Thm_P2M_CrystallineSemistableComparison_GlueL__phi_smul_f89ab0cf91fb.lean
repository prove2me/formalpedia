-- Prove2me | Theorems.hex_b9.hex_bd.Thm_P2M_CrystallineSemistableComparison_GlueL__phi_smul_f89ab0cf91fb
-- name    : P2M_CrystallineSemistableComparison_GlueL__phi_smul_f89ab0cf91fb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:43:27.914361+00:00
-- url     : https://prove2.me/theorems/b9bd524a-ce5b-5e87-9478-38c496519283
-- title:
--   P2 M Crystalline Semistable Comparison Glue L  phi smul f89ab0cf91fb: P2 M Crystalline Semistable Comparison Glue L  phi smul f89ab0cf91fb
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue L  phi smul f89ab0cf91fb construction uses the P2 M Crystalline Semistable Comparison Glue L  phi smul f89ab0cf91fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L30-L32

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

theorem P2M_CrystallineSemistableComparison_GlueL__phi_smul_f89ab0cf91fb {M : Model l K} (a : (dat Amp).Ch M) (j : ℕ) (c : (per l K).A) (y : ((dat Amp).A a).N j) :
    (dat Amp).phiA a j (c • y) = (per l K).φ c • (dat Amp).phiA a j y := by sorry

alias «CrystallineSemistableComparison».«GlueL'».«phi_smul» := P2M_CrystallineSemistableComparison_GlueL__phi_smul_f89ab0cf91fb
