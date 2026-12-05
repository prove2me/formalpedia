-- Prove2me | Theorems.hex_d0.hex_c7.Thm_WeilConjectures_TraceFormula_Proj_bijective_mapHom_of_isLE_isGE
-- name    : WeilConjectures.TraceFormula.Proj.bijective_mapHom_of_isLE_isGE
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:45.64981+00:00
-- url     : https://prove2.me/theorems/d0c7f4ce-350d-5461-925b-0e15aa9e804d
-- title:
--   Maps out of a bounded-above object below the range
-- statement:
--   Assume $\Phi$ preserves lower bounds, $V\le0$ and $\Phi(V)\le0$. For $Y\ge b$ and $k-n<b$, the map induced by $\Phi$ on morphisms $V[n]\to Y[k]$ is bijective (both sides vanish).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fe.hex_d2.Def_WeilConjectures_TraceFormula_TriangulatedHomBijectivity

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory
variable {𝒜 ℬ : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] [Category* ℬ] [Abelian ℬ]
  [HasDerivedCategory ℬ] (Φ : DerivedCategory 𝒜 ⥤ DerivedCategory ℬ) [Φ.CommShift ℤ]
  [Φ.IsTriangulated] (V : DerivedCategory 𝒜) (P : 𝒜 → Prop)

theorem WeilConjectures.TraceFormula.Proj.bijective_mapHom_of_isLE_isGE
    (hΦ : ∀ (X : DerivedCategory 𝒜) (b : ℤ), X.IsGE b → (Φ.obj X).IsGE b)
    [V.IsLE 0] (hV : (Φ.obj V).IsLE 0) (n k b : ℤ) (Y : DerivedCategory 𝒜) [Y.IsGE b]
    (h : k - n < b) : Function.Bijective (mapHom Φ (V⟦n⟧) (Y⟦k⟧)) := by sorry
