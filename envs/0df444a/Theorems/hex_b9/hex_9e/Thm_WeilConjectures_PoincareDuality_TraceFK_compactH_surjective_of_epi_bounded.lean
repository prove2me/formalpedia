-- Prove2me | Theorems.hex_b9.hex_9e.Thm_WeilConjectures_PoincareDuality_TraceFK_compactH_surjective_of_epi_bounded
-- name    : WeilConjectures.PoincareDuality.TraceFK.compactH_surjective_of_epi_bounded
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:53:16.72247+00:00
-- url     : https://prove2.me/theorems/b99eed0c-2ac1-5662-bf21-a3b08538bc41
-- title:
--   Top compactly supported cohomology is right exact
-- statement:
--   For $U$ as above and an epimorphism $u:F\to G$ with $F$ killed by $\ell^N$, $H^{2d}_c(U,u)$ is surjective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.PoincareDuality.TraceFK.compactH_surjective_of_epi_bounded
    {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hproj : TraceFormula.Additivity.LocallyProjective K p) (d : ℕ)
    [SmoothOfRelativeDimension d (j ≫ p)] (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0)
    {F G : SmallEtaleAbelianSheaf U} (u : F ⟶ G) [Epi u]
    (N : ℕ) (hN : ℓ ^ N • 𝟙 F = 0) :
    Function.Surjective ((compactH j (2 * d)).map u) := by sorry
