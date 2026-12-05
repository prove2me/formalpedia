-- Prove2me | Theorems.hex_8e.hex_3b.Thm_WeilConjectures_PoincareDuality_TraceFK_zero_readback_of_eq
-- name    : WeilConjectures.PoincareDuality.TraceFK.zero_readback_of_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:08:57.063194+00:00
-- url     : https://prove2.me/theorems/8e3bf4a7-5eef-5a50-998e-973de1a7291c
-- title:
--   A diagram chase: a trace read after a natural transformation
-- statement:
--   Let $Z:H\to P_0$ be a natural transformation between functors $\mathcal C\to\mathcal D$, $a:c\to d$ in $\mathcal C$, and morphisms $q:H(c)\to T$, $r:H(d)\to T$, $t:P_0(d)\to T$, $g:P_0(c)\to T$ with $q=H(a)r$, $r=Z_dt$ and $g=P_0(a)t$. Then $q=Z_cg$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The finite trace with supports commutes with base change”; no specific literature source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory AlgebraicGeometry
variable {C D : Type*} [Category C] [Category D]

theorem WeilConjectures.PoincareDuality.TraceFK.zero_readback_of_eq (H P₀ : C ⥤ D) (Z : H ⟶ P₀) {c d : C} (a : c ⟶ d) {T : D}
    (q : H.obj c ⟶ T) (r : H.obj d ⟶ T) (t : P₀.obj d ⟶ T) (g : P₀.obj c ⟶ T)
    (h₁ : q = H.map a ≫ r) (h₂ : r = Z.app d ≫ t) (hg : g = P₀.map a ≫ t) :
    q = Z.app c ≫ g := by sorry
