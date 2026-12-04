-- Prove2me | Theorems.hex_7d.hex_6d.Thm_P2M_GroundTheory_Arith_SchemeCoh_ProjSpace___segre_b65f13013ca9
-- name    : P2M_GroundTheory_Arith_SchemeCoh_ProjSpace___segre_b65f13013ca9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:51:28.318546+00:00
-- url     : https://prove2.me/theorems/7d6d6b21-c5b8-5801-9c20-0777443201e3
-- title:
--   P2 M Ground Theory Arith Scheme Coh Proj Space   segre b65f13013ca9: P2 M Ground Theory Arith Scheme Coh Proj Space   segre b65f13013ca9
-- statement:
--   The P2 M Ground Theory Arith Scheme Coh Proj Space   segre b65f13013ca9 construction uses the P2 M Ground Theory Arith Scheme Coh Proj Space   segre b65f13013ca9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/SegreGlue.lean#L224-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/SegreGlue.lean#L224-L226

import Mathlib
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_b9.hex_e0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SegreGlue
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
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A : Type u) [CommRing A] (n m : ℕ)
variable {n m}
variable {A}
variable (A)

theorem P2M_GroundTheory_Arith_SchemeCoh_ProjSpace___segre_b65f13013ca9 (i : Fin (n + 1)) (j : Fin (m + 1)) :
    (segreOpen A i j).ι ≫ segre A n m = segreLocal A i j := by sorry

alias «GroundTheory».«Arith».«SchemeCoh».«ProjSpace».«ι_segre» := P2M_GroundTheory_Arith_SchemeCoh_ProjSpace___segre_b65f13013ca9
