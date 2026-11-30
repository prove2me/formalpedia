-- Prove2me | Theorems.hex_4b.hex_7e.Thm_GroundTheory_Arith_SchemeCoh_CechOrdered_cls_altProj
-- name    : GroundTheory.Arith.SchemeCoh.CechOrdered.cls_altProj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T23:28:37.124154+00:00
-- url     : https://prove2.me/theorems/4b7ecba2-49b9-4637-b34c-db6339993033
-- title:
--   Cech Ordered: cls alt Proj
-- statement:
--   The Cech Ordered construction uses the cls alt Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechOrdered.lean#L606-L610
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechOrdered.lean#L606-L610

import Mathlib
import Definitions.hex_e2.hex_15.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechLeray
import Definitions.hex_01.hex_d2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechOrdered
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
open CategoryTheory Opposite TopologicalSpace
universe w u
open GroundTheory.Arith.SchemeCoh.CechOrdered
variable {ι : Type w} [LinearOrder ι] {X : TopCat.{u}} (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u})
  (U : ι → Opens X)
variable {P U}

theorem GroundTheory.Arith.SchemeCoh.CechOrdered.cls_altProj (q : ℕ) (σ : Cochain P U (q + 1)) (hσ : d P U (q + 1) σ = 0) :
    cls (altProj P U (q + 1) σ) (by rw [d_altProj, hσ, map_zero]) = cls σ hσ := by sorry
