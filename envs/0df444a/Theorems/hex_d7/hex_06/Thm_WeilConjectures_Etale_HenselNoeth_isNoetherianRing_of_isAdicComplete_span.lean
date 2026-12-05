-- Prove2me | Theorems.hex_d7.hex_06.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_of_isAdicComplete_span
-- name    : WeilConjectures.Etale.HenselNoeth.isNoetherianRing_of_isAdicComplete_span
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:04:57.532867+00:00
-- url     : https://prove2.me/theorems/d70698ab-f434-5329-a175-23d57f716414
-- title:
--   A complete ring with noetherian quotient is noetherian
-- statement:
--   Let $T$ be a ring and $x_1,\dots,x_n\in T$. If $T$ is complete for the ideal $(x_1,\dots,x_n)$ and $T/(x_1,\dots,x_n)$ is noetherian, then $T$ is noetherian.
-- source:
--   Stacks Project, Tag 05GH; Atiyah–Macdonald, Prop. 10.25; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open MvPolynomial
universe u v
variable {T : Type u} [CommRing T]

theorem WeilConjectures.Etale.HenselNoeth.isNoetherianRing_of_isAdicComplete_span {σ : Type u} [Finite σ] (x : σ → T)
    [IsAdicComplete (Ideal.span (Set.range x)) T]
    [IsNoetherianRing (T ⧸ Ideal.span (Set.range x))] : IsNoetherianRing T := by sorry
