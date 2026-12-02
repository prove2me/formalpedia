-- Prove2me | Theorems.hex_53.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_bijective_app_of_iso
-- name    : GroundTheory.Arith.SchemeCoh.bijective_app_of_iso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:19.865727+00:00
-- url     : https://prove2.me/theorems/53a82af5-6e87-581f-aaa3-a62ea6a2865d
-- title:
--   Scheme Coh: bijective app of iso
-- statement:
--   The Scheme Coh construction uses the bijective app of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CokernelCoherent.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CokernelCoherent.lean#L74-L80

import Mathlib
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}} {F G : X.Modules} (φ : F ⟶ G)

theorem GroundTheory.Arith.SchemeCoh.bijective_app_of_iso {M N : X.Modules} (e : M ≅ N) (U : X.Opens) :
    Function.Bijective (e.hom.app U) := by sorry
