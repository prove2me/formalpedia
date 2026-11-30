-- Prove2me | Theorems.hex_bb.hex_6d.Thm_AlgebraicGeometry_Scheme_subsingleton_etale_additive_one_of_isAffine
-- name    : AlgebraicGeometry.Scheme.subsingleton_etale_additive_one_of_isAffine
-- status  : Proved
-- author  : @tomasz
-- created : 2026-11-28T04:03:55.517939+00:00
-- url     : https://prove2.me/theorems/bb6d0a01-5d9c-4aa2-883b-799d56f7eb10
-- title:
--   Degree-one additive étale cohomology of an affine scheme vanishes
-- statement:
--   Degree-one cohomology of the additive structure sheaf in the small étale site of an affine scheme vanishes. The statement uses the additive sheaf from the scalar-extension comparison.
-- source:
--   Stacks Project, Theorem 59.22.4, https://stacks.math.columbia.edu/tag/03P2.

import Definitions.hex_ca.hex_54.Def_AlgebraicGeometry_EtaleAdditiveStructureSheaf

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
universe u

theorem AlgebraicGeometry.Scheme.subsingleton_etale_additive_one_of_isAffine
    (X : Scheme.{u}) [IsAffine X] :
    Subsingleton ((PhilipponEtaleAdditiveStructureSheaf.sheaf X).H 1) := by sorry
