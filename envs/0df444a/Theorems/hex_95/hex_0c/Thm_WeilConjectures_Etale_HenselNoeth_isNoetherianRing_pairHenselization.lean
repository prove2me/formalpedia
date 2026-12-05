-- Prove2me | Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
-- name    : WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:17.882145+00:00
-- url     : https://prove2.me/theorems/950cd62d-100a-5357-961f-45d454a7d866
-- title:
--   The henselization of a Noetherian pair is Noetherian
-- statement:
--   For a Noetherian ring $A$ and an ideal $I$, the henselization $A^h$ of the pair $(A,I)$ (the colimit of étale $A$-algebras $B$ with $A/I\cong B/IB$, `pairHenselization I`) is a Noetherian ring.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.4 (tag 0AGV): the henselization of a Noetherian pair is Noetherian, p. 36. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.Etale WeilConjectures.Etale.Henselization
universe u

theorem WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) : IsNoetherianRing (pairHenselization I) := by sorry
