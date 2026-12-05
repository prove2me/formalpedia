-- Prove2me | Theorems.hex_cf.hex_dd.Thm_WeilConjectures_TraceFormula_Finiteness_pow_eq_zero_of_rho_eq_zero
-- name    : WeilConjectures.TraceFormula.Finiteness.pow_eq_zero_of_rho_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:06:57.15987+00:00
-- url     : https://prove2.me/theorems/cfdddc2d-e68a-5fef-997a-14baffed73e4
-- title:
--   The kernel of the strict henselization map is nil
-- statement:
--   In the Frobenius sandwich setting of this file, if `rho g s'` $(x)=0$ then $x^{p^N}=0$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]
variable {N : ℕ} {X X' : Scheme.{0}} (g : X' ⟶ X) (fX : X ⟶ Spec (.of (ZMod p))) (k : X ⟶ X')
  {FX : X ⟶ X} {FX' : X' ⟶ X'} (hFX : IsFrobPow p N fX FX) (hFX' : IsFrobPow p N (g ≫ fX) FX')
  (hk : k ≫ g = FX) (hk' : g ≫ k = FX')
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')
include hFX hFX' hk hk'

theorem WeilConjectures.TraceFormula.Finiteness.pow_eq_zero_of_rho_eq_zero (x : OSh (s' ≫ g)) (hx : rho g s' x = 0) :
    x ^ p ^ N = 0 := by sorry
