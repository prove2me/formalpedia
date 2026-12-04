-- Prove2me | Theorems.hex_ab.hex_8b.Thm_P2M_CrystallineSemistableComparison_GlueL__red_cup_464109657871
-- name    : P2M_CrystallineSemistableComparison_GlueL__red_cup_464109657871
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:37:08.422696+00:00
-- url     : https://prove2.me/theorems/ab8b59d7-4057-5cee-959c-8e8a7c0966b5
-- title:
--   P2 M Crystalline Semistable Comparison Glue L  red cup 464109657871: P2 M Crystalline Semistable Comparison Glue L  red cup 464109657871
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue L  red cup 464109657871 construction uses the P2 M Crystalline Semistable Comparison Glue L  red cup 464109657871 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L55-L58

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

theorem P2M_CrystallineSemistableComparison_GlueL__red_cup_464109657871 (hC : B.CompatH l) (M : Model l K) (k : Bool) (n i j : ℕ) (x : (M.HS k i).M (n + 1)) (y : (M.HS k j).M (n + 1)) :
    (M.HS k (i + j)).r n ((CH.mulP (B.OcA (B.schFn M.p) (okToOC l K) k (n + 1))).cup rfl x y) =
      (CH.mulP (B.OcA (B.schFn M.p) (okToOC l K) k n)).cup rfl ((M.HS k i).r n x) ((M.HS k j).r n y) := by sorry

alias «CrystallineSemistableComparison».«GlueL'».«red_cup» := P2M_CrystallineSemistableComparison_GlueL__red_cup_464109657871
