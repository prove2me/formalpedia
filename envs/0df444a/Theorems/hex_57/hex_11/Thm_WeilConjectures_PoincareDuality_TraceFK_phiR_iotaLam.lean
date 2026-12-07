-- Prove2me | Theorems.hex_57.hex_11.Thm_WeilConjectures_PoincareDuality_TraceFK_phiR_iotaLam
-- name    : WeilConjectures.PoincareDuality.TraceFK.phiR_iotaLam
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:26.864795+00:00
-- url     : https://prove2.me/theorems/57118e8e-bc57-536a-a096-1adf54bc4f40
-- title:
--   The identification Λ_ν ≅ μ across levels
-- statement:
--   For compatible primitive roots of unity ($\eta^\ell=\zeta$), the identifications $\Lambda_\nu\cong\mu_{\ell^{\nu+1}}$ commute with the inclusions $\Lambda_\nu\to\Lambda_{\nu+1}$ and $\mu_{\ell^{\nu+1}}\to\mu_{\ell^{\nu+2}}$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKKummerLevelInclusion

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.TraceFormula.Assembly (iotaLam)
open private WeilConjectures.PoincareDuality.TraceFK.n from Definitions.hex_f3.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKKummerLevelInclusion
open private n from Definitions.hex_f3.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKKummerLevelInclusion
variable {X : Scheme.{0}} (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)
variable {R : Type} [CommRing R] (s : X ⟶ Spec (.of R))
  {ζ η : R} (hζ : ζ ^ n ℓ ν = 1) (hη : η ^ n ℓ (ν + 1) = 1)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.phiR_iotaLam (h : η ^ ℓ = ζ) :
    phiR s (n ℓ ν) hζ ≫ (kummerInclusion (X := X) ℓ ν).τ₁ =
      (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (iotaLam.{0} ℓ ν) ≫
        phiR s (n ℓ (ν + 1)) hη := by sorry
