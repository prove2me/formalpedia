-- Prove2me | Theorems.hex_95.hex_5a.Thm_GroundTheory_Arith_Modular_presheaf_map_map_apply
-- name    : GroundTheory.Arith.Modular.presheaf_map_map_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T17:28:58.98953+00:00
-- url     : https://prove2.me/theorems/955a7e72-64fa-546b-8f6b-b6628a07d7d6
-- title:
--   Modular: presheaf map map apply
-- statement:
--   The Modular construction uses the presheaf map map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassGenus.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassGenus.lean#L14-L16

import Mathlib
import Definitions.hex_b7.hex_35.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCechCurve
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
import Definitions.hex_7b.hex_25.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular

theorem GroundTheory.Arith.Modular.presheaf_map_map_apply {Y : Scheme.{u}} {A B C : Y.Opens} (f : op C ⟶ op B) (g : op B ⟶ op A)
    (s : Γ(Y, C)) : Y.presheaf.map g (Y.presheaf.map f s) = Y.presheaf.map (f ≫ g) s := by sorry
