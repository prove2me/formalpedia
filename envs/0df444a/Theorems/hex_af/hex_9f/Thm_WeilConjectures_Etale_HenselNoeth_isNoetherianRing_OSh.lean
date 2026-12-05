-- Prove2me | Theorems.hex_af.hex_9f.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_OSh
-- name    : WeilConjectures.Etale.HenselNoeth.isNoetherianRing_OSh
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:05:17.201149+00:00
-- url     : https://prove2.me/theorems/af9f8d75-cef6-5466-b2d2-a21caf5d2194
-- title:
--   The strict henselization of a noetherian ring at a geometric point is noetherian
-- statement:
--   For a noetherian ring $A$ and a geometric point $s$ of $\operatorname{Spec}A$, the strict henselization $\mathcal O^{sh}_s$ is noetherian.
-- source:
--   Stacks Project, Tag 06LJ; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of A))

theorem WeilConjectures.Etale.HenselNoeth.isNoetherianRing_OSh [IsNoetherianRing A] : IsNoetherianRing (OSh s) := by sorry
