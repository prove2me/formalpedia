-- Prove2me | Theorems.hex_94.hex_8d.Thm_CrystallineSemistableComparison_GlueE_tower_smul_zero
-- name    : CrystallineSemistableComparison.GlueE.tower_smul_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:54:57.793057+00:00
-- url     : https://prove2.me/theorems/948d66be-da99-57f5-a674-4644ec415284
-- title:
--   Glue E: tower smul zero
-- statement:
--   The Glue E construction uses the tower smul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/TowerSmulZero.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/TowerSmulZero.lean#L38-L41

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

theorem CrystallineSemistableComparison.GlueE.tower_smul_zero {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : ℕ → (C ⥤ ModuleCat.{w} R))
    (r : ∀ n, F (n + 1) ⟶ F n) (j n : ℕ) (c : R) (h : ∀ (T : C) (x : (F n).obj T), c • x = 0) (x : (CH.towerH F r j).M n) :
    c • x = 0 := by sorry
