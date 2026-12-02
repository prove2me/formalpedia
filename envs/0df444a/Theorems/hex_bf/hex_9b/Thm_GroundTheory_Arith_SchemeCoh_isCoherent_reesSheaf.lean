-- Prove2me | Theorems.hex_bf.hex_9b.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_reesSheaf
-- name    : GroundTheory.Arith.SchemeCoh.isCoherent_reesSheaf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:05:49.642154+00:00
-- url     : https://prove2.me/theorems/bf9b5c01-7e29-5b9b-b88d-11fa6c94a064
-- title:
--   Scheme Coh: is Coherent rees Sheaf
-- statement:
--   The Scheme Coh construction uses the is Coherent rees Sheaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSheafBase.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSheafBase.lean#L54-L57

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

theorem GroundTheory.Arith.SchemeCoh.isCoherent_reesSheaf (hF : IsCoherent F) : IsCoherent (reesSheaf I F) := by sorry
