-- Prove2me | Theorems.hex_5a.hex_30.Thm_CrystallineSemistableComparison_GlueE_lim_smul_fun
-- name    : CrystallineSemistableComparison.GlueE.lim_smul_fun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:55:01.821846+00:00
-- url     : https://prove2.me/theorems/5a30d85a-6a8f-555f-ad9c-163c071e739e
-- title:
--   Glue E: lim smul fun
-- statement:
--   The Glue E construction uses the lim smul fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/TowerSmulZero.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/TowerSmulZero.lean#L48-L48

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_bd.hex_42.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_TowerSmulZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.GlueE

theorem CrystallineSemistableComparison.GlueE.lim_smul_fun {R : Type} [CommRing R] (S : Sys.{w} R) (c : R) (x : S.lim) : (c • x).1 = fun n => c • x.1 n := by sorry
