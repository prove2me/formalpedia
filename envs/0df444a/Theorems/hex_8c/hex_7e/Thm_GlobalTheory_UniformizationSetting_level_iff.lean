-- Prove2me | Theorems.hex_8c.hex_7e.Thm_GlobalTheory_UniformizationSetting_level_iff
-- name    : GlobalTheory.UniformizationSetting.level_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:08:30.399832+00:00
-- url     : https://prove2.me/theorems/8c7e71ac-e2d4-5aa9-91d0-5673bbcee509
-- title:
--   Uniformization Setting: level iff
-- statement:
--   The Uniformization Setting construction uses the level iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueLevelIso.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueLevelIso.lean#L50-L54

import Mathlib
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Definitions.hex_e2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLevelIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (SymTriv Level Step FormalTorus Lv pr torus_w)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UniformizationSetting
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G]
  [IsCommMonObj G] {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
local notation "𝔪" => IsLocalRing.maximalIdeal V
omit [IsLocalRing V] [Module.Free ℤ X] [Module.Finite ℤ X]

theorem GlobalTheory.UniformizationSetting.level_iff {I : Ideal V} {P : CP G} {e : ℕ} {Pe : CP (thickObj V I e G)} (h : IsLevelCP I e Pe P)
    {i : splitTorus (Lv I e) X ⟶ thickObj V I e G} (hi : IsMonHom i) :
    Nonempty (SymTriv P (i.left ≫ pr I e G) (torus_w i)) ↔ ∃ σ : CubTriv Pe.c i, σ.Even := by sorry
