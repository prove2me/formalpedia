-- Prove2me | Theorems.hex_d8.hex_2a.Thm_CrystallineSemistableComparison_GlueE_modF_smul
-- name    : CrystallineSemistableComparison.GlueE.modF_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:55:02.148205+00:00
-- url     : https://prove2.me/theorems/d82a05d0-7e54-5160-81fd-b19321cf71ab
-- title:
--   Glue E: mod F smul
-- statement:
--   The Glue E construction uses the mod F smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/TowerSmulZero.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/TowerSmulZero.lean#L33-L36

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

theorem CrystallineSemistableComparison.GlueE.modF_smul {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (A : C ⥤ CommAlgCat.{w} R) (r : R)
    (h : ∀ T, algebraMap R (A.obj T) r = 0) (T : C) (x : (CH.modF A).obj T) : r • x = 0 := by sorry
