-- Prove2me | Theorems.hex_79.hex_8b.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_b58b74391d78
-- name    : P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_b58b74391d78
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:17:20.775138+00:00
-- url     : https://prove2.me/theorems/798bdf65-05d8-5942-992d-21813bbe3a50
-- title:
--   P2 M Ground Theory Arith Scheme Coh surjective cokernel   app b58b74391d78: P2 M Ground Theory Arith Scheme Coh surjective cokernel   app b58b74391d78
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh surjective cokernel   app b58b74391d78 construction uses the P2 M Ground Theory Arith Scheme Coh surjective cokernel   app b58b74391d78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CokernelCoherent.lean#L97-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/CokernelCoherent.lean#L97-L109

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

theorem P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_b58b74391d78 [F.IsQuasicoherent] [G.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) : Function.Surjective ((cokernel.π φ).app U) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«surjective_cokernel_π_app» := P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_b58b74391d78
