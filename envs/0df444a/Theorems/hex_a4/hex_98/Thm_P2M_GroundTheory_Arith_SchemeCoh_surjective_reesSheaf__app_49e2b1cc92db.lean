-- Prove2me | Theorems.hex_a4.hex_98.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_reesSheaf__app_49e2b1cc92db
-- name    : P2M_GroundTheory_Arith_SchemeCoh_surjective_reesSheaf__app_49e2b1cc92db
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:06:05.35972+00:00
-- url     : https://prove2.me/theorems/a49878df-2252-5d84-a99c-d17109f83de4
-- title:
--   P2 M Ground Theory Arith Scheme Coh surjective rees Sheaf  app 49e2b1cc92db: P2 M Ground Theory Arith Scheme Coh surjective rees Sheaf  app 49e2b1cc92db
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh surjective rees Sheaf  app 49e2b1cc92db construction uses the P2 M Ground Theory Arith Scheme Coh surjective rees Sheaf  app 49e2b1cc92db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSheafBase.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSheafBase.lean#L59-L63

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
variable {I F}

theorem P2M_GroundTheory_Arith_SchemeCoh_surjective_reesSheaf__app_49e2b1cc92db (hF : IsCoherent F) {W : (reesScheme I X).Opens}
    (hW : IsAffineOpen W) : Function.Surjective ((reesSheafπ I F).app W) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«surjective_reesSheafπ_app» := P2M_GroundTheory_Arith_SchemeCoh_surjective_reesSheaf__app_49e2b1cc92db
