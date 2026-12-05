-- Prove2me | Theorems.hex_db.hex_07.Thm_WeilConjectures_PoincareDuality_TraceFK_higherDirectImageRightDerivedNatIso_fac_resolution
-- name    : WeilConjectures.PoincareDuality.TraceFK.higherDirectImageRightDerivedNatIso_fac_resolution
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:22:11.808048+00:00
-- url     : https://prove2.me/theorems/db073ee6-2982-5741-80cf-9d5264f931f0
-- title:
--   Higher direct images as right derived functors, on resolutions
-- statement:
--   The identification $R^{n+1}f_*\cong R^{n+1}(f_*)$ is computed on an injective resolution by the homology of the pushed-forward resolution.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_19.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRightDerivedNat

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.PoincareDuality.TraceFK.higherDirectImageRightDerivedNatIso_fac_resolution
    {P S : Scheme.{0}} (f : P ⟶ S) {F : SmallEtaleAbelianSheaf P}
    (R : InjectiveResolution F) (n : ℕ) :
    (higherDirectImageRightDerivedNatIso f (n + 1)).hom.app F =
      (higherDirectImageIsoHomology f R n).hom ≫
        (R.isoRightDerivedObj (smallEtalePushforward f) (n + 1)).inv := by sorry
