-- Prove2me | Theorems.hex_8d.hex_1f.Thm_WeilConjectures_PoincareDuality_hcMap_transport
-- name    : WeilConjectures.PoincareDuality.hcMap_transport
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:55:19.78931+00:00
-- url     : https://prove2.me/theorems/8d1f0a3a-af2c-5fcd-9a2e-df1ff4816fa9
-- title:
--   Compactly supported maps transported to a compactified neighbourhood
-- statement:
--   The maps induced on compactly supported cohomology of generator sheaves on $V_1$ agree with those computed on the compactification $C\setminus D$ through $f$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

theorem WeilConjectures.PoincareDuality.hcMap_transport {V V₁ W C D : Scheme.{0}} (j : V ⟶ (openCompl i).toScheme)
    [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V) [IsOpenImmersion h₁] (iD : D ⟶ C)
    [IsClosedImmersion iD] (e : V₁ ⟶ (openCompl iD).toScheme) [IsIso e] (f : C ⟶ Xb) [IsFinite f]
    (hf : e ≫ jCompl iD ≫ f = h₁ ≫ j ≫ jCompl i) (h : W ⟶ V₁) [AlgebraicGeometry.Etale h]
    (ν r : ℕ) (H : hcMap iD (shriekGenMap ℓ e h ν) r = 0) :
    hcMap i (shriekGenMap ℓ (h₁ ≫ j) h ν) r = 0 := by sorry
