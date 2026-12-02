-- Prove2me | Theorems.hex_85.hex_c9.Thm_P2M_GroundTheory_Arith_SchemeCoh_theta__unitPr_e656e9995f51
-- name    : P2M_GroundTheory_Arith_SchemeCoh_theta__unitPr_e656e9995f51
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:19:21.605873+00:00
-- url     : https://prove2.me/theorems/85c91b16-2633-5cd2-a7ae-d95307ec6037
-- title:
--   P2 M Ground Theory Arith Scheme Coh theta  unit Pr e656e9995f51: P2 M Ground Theory Arith Scheme Coh theta  unit Pr e656e9995f51
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh theta  unit Pr e656e9995f51 construction uses the P2 M Ground Theory Arith Scheme Coh theta  unit Pr e656e9995f51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSections.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSections.lean#L66-L68

import Mathlib
import Definitions.hex_0a.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheafBase
import Definitions.hex_92.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackBaseChange
import Definitions.hex_ea.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSections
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
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V : X.Opens}
variable (hF : IsCoherent F) (hV : IsAffineOpen V)

theorem P2M_GroundTheory_Arith_SchemeCoh_theta__unitPr_e656e9995f51 (m : Γ(F, V)) :
    theta₁ hF hV (unitPr I F V m) = PolynomialModule.single Γ(X, V) 0 m := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«theta₁_unitPr» := P2M_GroundTheory_Arith_SchemeCoh_theta__unitPr_e656e9995f51
