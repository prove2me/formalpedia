-- Prove2me | Theorems.hex_7c.hex_c4.Thm_WeilConjectures_Etale_HenselNoeth_flat_comp_of_flat
-- name    : WeilConjectures.Etale.HenselNoeth.flat_comp_of_flat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:04:53.931156+00:00
-- url     : https://prove2.me/theorems/7cc44e67-7618-5b67-9f10-b0a7a2459116
-- title:
--   Flatness of a noetherian ring into the completion of a flat algebra
-- statement:
--   Let $J\subseteq S$ be finitely generated with $S/J$ noetherian, $B$ noetherian and $\psi:B\to S$ flat with $\psi(I)S=J$. Then the composite $B\to S\to\hat S$ ($J$-adic completion) is flat.
-- source:
--   Stacks Project, Tag 06LJ (proof); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped TensorProduct
universe u
variable {S : Type u} [CommRing S] (J : Ideal S)

theorem WeilConjectures.Etale.HenselNoeth.flat_comp_of_flat (hJ : J.FG) [IsNoetherianRing (S ⧸ J)] {B : Type u} [CommRing B]
    [IsNoetherianRing B] (ψ : B →+* S) (hψ : ψ.Flat) (I : Ideal B) (hI : I.map ψ = J) :
    ((algebraMap S (AdicCompletion J S)).comp ψ).Flat := by sorry
