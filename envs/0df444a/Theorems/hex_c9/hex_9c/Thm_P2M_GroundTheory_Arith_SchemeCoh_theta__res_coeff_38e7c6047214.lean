-- Prove2me | Theorems.hex_c9.hex_9c.Thm_P2M_GroundTheory_Arith_SchemeCoh_theta__res_coeff_38e7c6047214
-- name    : P2M_GroundTheory_Arith_SchemeCoh_theta__res_coeff_38e7c6047214
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:38:28.742155+00:00
-- url     : https://prove2.me/theorems/c99cc76e-647c-5fe6-8a2e-7ae8540c1e97
-- title:
--   P2 M Ground Theory Arith Scheme Coh theta  res coeff 38e7c6047214: P2 M Ground Theory Arith Scheme Coh theta  res coeff 38e7c6047214
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh theta  res coeff 38e7c6047214 construction uses the P2 M Ground Theory Arith Scheme Coh theta  res coeff 38e7c6047214 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesNatural.lean#L76-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesNatural.lean#L76-L102

import Mathlib
import Definitions.hex_a3.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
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
  {F : X.Modules} {V V' : X.Opens} (hle : V' ≤ V)
variable (hF : IsCoherent F) (hV : IsAffineOpen V) (hV' : IsAffineOpen V')

theorem P2M_GroundTheory_Arith_SchemeCoh_theta__res_coeff_38e7c6047214
    (y : Γ((Scheme.Modules.pullback (reesPr I X)).obj F, reesPr I X ⁻¹ᵁ V)) (n : ℕ) :
    (theta₁ hF hV' (resF _ (Scheme.Hom.preimage_mono _ hle) y)).coeff n =
      resF F hle ((theta₁ hF hV y).coeff n) := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«theta₁_res_coeff» := P2M_GroundTheory_Arith_SchemeCoh_theta__res_coeff_38e7c6047214
