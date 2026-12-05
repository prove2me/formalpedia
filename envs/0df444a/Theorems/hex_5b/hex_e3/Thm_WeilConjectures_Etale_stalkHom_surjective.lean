-- Prove2me | Theorems.hex_5b.hex_e3.Thm_WeilConjectures_Etale_stalkHom_surjective
-- name    : WeilConjectures.Etale.stalkHom_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:56:39.284472+00:00
-- url     : https://prove2.me/theorems/5be31591-6b98-531a-8c8a-e4522cc44845
-- title:
--   Surjectivity of the stalk map of a finite pushforward
-- statement:
--   Let $f:Y\to X$ be a finite morphism (universe $u$), $s$ a geometric point of $X$ with values in an algebraically closed field, and $G$ an abelian sheaf on $Y_{ét}$. The map $(f_*G)_s\to\prod_{t\mapsto s}G_t$ to the product of the stalks of $G$ at the points of the fibre over $s$ is surjective.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 1600000`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} (f : Y ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)
variable {f s}
variable [IsFinite f] [IsAlgClosed Ω]
set_option maxHeartbeats 1600000

theorem WeilConjectures.Etale.stalkHom_surjective (G : SmallEtaleAbelianSheaf Y) :
    Function.Surjective (stalkHom f s G) := by sorry
