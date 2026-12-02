-- Prove2me | Theorems.hex_62.hex_11.Thm_P2M_GroundTheory_Arith_SchemeCoh_reesSheaf____a619b00ad715
-- name    : P2M_GroundTheory_Arith_SchemeCoh_reesSheaf____a619b00ad715
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:12:22.244819+00:00
-- url     : https://prove2.me/theorems/6211209b-248d-5487-805a-5f85669d8e8e
-- title:
--   P2 M Ground Theory Arith Scheme Coh rees Sheaf    a619b00ad715: P2 M Ground Theory Arith Scheme Coh rees Sheaf    a619b00ad715
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh rees Sheaf    a619b00ad715 construction uses the P2 M Ground Theory Arith Scheme Coh rees Sheaf    a619b00ad715 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSheafBase.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSheafBase.lean#L41-L42

import Mathlib
import Definitions.hex_62.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesRing
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Definitions.hex_0a.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheafBase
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
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] (I : Ideal A) {X : Scheme.{u}} [X.Over (Spec (.of A))]
  (F : X.Modules)

theorem P2M_GroundTheory_Arith_SchemeCoh_reesSheaf____a619b00ad715 : reesSheafπ I F ≫ reesSheafι I F = reesUnit I F := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«reesSheafπ_ι» := P2M_GroundTheory_Arith_SchemeCoh_reesSheaf____a619b00ad715
