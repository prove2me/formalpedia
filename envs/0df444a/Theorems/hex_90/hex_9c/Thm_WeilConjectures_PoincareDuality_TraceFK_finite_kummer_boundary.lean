-- Prove2me | Theorems.hex_90.hex_9c.Thm_WeilConjectures_PoincareDuality_TraceFK_finite_kummer_boundary
-- name    : WeilConjectures.PoincareDuality.TraceFK.finite_kummer_boundary
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:07:27.18305+00:00
-- url     : https://prove2.me/theorems/909cb702-ee4b-5f42-ad76-24fbee63e8c0
-- title:
--   Finite pushforward commutes with the Kummer boundary
-- statement:
--   For finite $f:X\to Y$ with $n$ invertible on both and a map of Kummer sequences $f_*(\text{Kummer}_X)\to\text{Kummer}_Y$, the boundary $H^1(\mathbb G_m)\to H^2(\mu_n)$ commutes with the induced maps.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_e7.hex_8f.Def_WeilConjectures_Etale_Kummer

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.finite_kummer_boundary {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (n : ℕ) [NeZero n] (hx : IsUnit (n : Γ(X, ⊤))) (hy : IsUnit (n : Γ(Y, ⊤)))
    (a : (Kummer.shortComplex X n).map (smallEtalePushforward f) ⟶ Kummer.shortComplex Y n)
    (z : (Gm X).H 1) :
    Sheaf.H.map a.τ₁ 2 ((HFiniteEquiv f (mu X n) 2).symm
      (z.comp (Kummer.shortExact n hx).extClass rfl)) =
      (Sheaf.H.map a.τ₃ 1 ((HFiniteEquiv f (Gm X) 1).symm z)).comp
        (Kummer.shortExact n hy).extClass rfl := by sorry
