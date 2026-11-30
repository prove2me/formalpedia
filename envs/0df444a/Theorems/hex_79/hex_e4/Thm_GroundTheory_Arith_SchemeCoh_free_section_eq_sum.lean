-- Prove2me | Theorems.hex_79.hex_e4.Thm_GroundTheory_Arith_SchemeCoh_free_section_eq_sum
-- name    : GroundTheory.Arith.SchemeCoh.free_section_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:31:31.577998+00:00
-- url     : https://prove2.me/theorems/79e4f2af-2aa3-40fe-b7a8-a60df742da01
-- title:
--   Scheme Coh: free section eq sum
-- statement:
--   The Scheme Coh construction uses the free section eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L105-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/ImmersionPush.lean#L105-L114

import Mathlib
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X Y : Scheme.{u}}
variable (i : X ⟶ Y)
attribute [local instance] Abelian.hasFiniteBiproducts
variable {Y : Scheme.{u}}

theorem GroundTheory.Arith.SchemeCoh.free_section_eq_sum {κ : Type u} [Fintype κ] (W : Y.Opens)
    (z : (SheafOfModules.free (R := Y.ringCatSheaf) κ).val.obj (op W)) :
    ∃ c : κ → Γ(Y, W), z = ∑ k, (SheafOfModules.ιFree (R := Y.ringCatSheaf) k).val.app (op W)
      (c k) := by sorry
