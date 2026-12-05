-- Prove2me | Theorems.hex_64.hex_15.Thm_WeilConjectures_PoincareDuality_Normalization_indEtaleQuot_of_indEtale
-- name    : WeilConjectures.PoincareDuality.Normalization.indEtaleQuot_of_indEtale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:51:59.210975+00:00
-- url     : https://prove2.me/theorems/641581c4-8d4a-5fd2-950b-4e31a72e8b6a
-- title:
--   Quotients of ind-étale algebras over a finite type algebra
-- statement:
--   If $A$ is noetherian and ind-étale over a finite type $k$-algebra $R_0$, then every quotient $A/p$ by a prime has an ind-étale quotient presentation.
-- source:
--   Auxiliary lemma of this formalization (normalization, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5a.hex_67.Def_WeilConjectures_PoincareDuality_AcycLocalNormalization

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.Normalization
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.PoincareDuality.Normalization.indEtaleQuot_of_indEtale {k R₀ A : Type} [Field k] [CommRing R₀] [Algebra k R₀]
    [Algebra.FiniteType k R₀] [CommRing A] [Algebra R₀ A] [IsNoetherianRing A]
    (hA : IndEtale R₀ A) (p : Ideal A) [p.IsPrime] : Nonempty (IndEtaleQuot (A ⧸ p)) := by sorry
