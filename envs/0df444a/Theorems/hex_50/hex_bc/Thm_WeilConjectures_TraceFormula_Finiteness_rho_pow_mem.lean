-- Prove2me | Theorems.hex_50.hex_bc.Thm_WeilConjectures_TraceFormula_Finiteness_rho_pow_mem
-- name    : WeilConjectures.TraceFormula.Finiteness.rho_pow_mem
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:06:54.686405+00:00
-- url     : https://prove2.me/theorems/50bcd46c-76f2-5543-ae28-e21450ec7d47
-- title:
--   High powers come from the base
-- statement:
--   In the Frobenius sandwich setting of this file, every $y\in\mathcal O^{sh}_{s'}$ has $y^{p^N}$ in the image of `rho g s'`.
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
include hFX' hk'

theorem WeilConjectures.TraceFormula.Finiteness.rho_pow_mem (y : OSh s') : ∃ x : OSh (s' ≫ g), rho g s' x = y ^ p ^ N := by sorry
