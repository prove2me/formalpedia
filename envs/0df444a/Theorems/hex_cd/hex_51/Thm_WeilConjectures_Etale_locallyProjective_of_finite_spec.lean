-- Prove2me | Theorems.hex_cd.hex_51.Thm_WeilConjectures_Etale_locallyProjective_of_finite_spec
-- name    : WeilConjectures.Etale.locallyProjective_of_finite_spec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:18.018787+00:00
-- url     : https://prove2.me/theorems/cd518dc9-a1e2-5a0b-ad83-9d8070f07778
-- title:
--   A finite morphism to the spectrum of a finitely generated algebra is locally projective
-- statement:
--   Let $K$ be a field, $B$ a finitely generated $K$-algebra and $f:Z\to\operatorname{Spec}B$ finite. Then $f$ is locally projective over $K$ (`LocallyProjective K f`): locally on $\operatorname{Spec}B$ it is a closed subscheme of a projective space.
--   `LocallyProjective K p` means that, locally on the target, $p$ is a closed subscheme of a projective space over the spectrum of a finitely generated $K$-algebra.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.45.16 (tag 0B3I, a finite morphism is projective), p. 108. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

theorem WeilConjectures.Etale.locallyProjective_of_finite_spec (K : Type) [Field K] (B : Type) [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] {Z : Scheme.{0}} (f : Z ⟶ Spec (.of B)) [IsFinite f] :
    LocallyProjective K f := by sorry
