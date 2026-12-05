-- Prove2me | Theorems.hex_5c.hex_6c.Thm_WeilConjectures_Etale_locallyProjective_of_finite_over_spec
-- name    : WeilConjectures.Etale.locallyProjective_of_finite_over_spec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:41.54195+00:00
-- url     : https://prove2.me/theorems/5c6cc627-1b60-5b64-91a1-428a72d998b0
-- title:
--   A finite morphism to a scheme finite over a finitely generated algebra is locally projective
-- statement:
--   Let $K$ be a field, $B$ a finitely generated $K$-algebra, $s:Q\to\operatorname{Spec}B$ finite and $\zeta:Z\to Q$ finite. Then $\zeta$ is locally projective over $K$ (locally a closed subscheme of some $\mathbb P^N$ over an affine of finite type).
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.45.16 (tag 0B3I, a finite morphism is projective), p. 108; Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.21.11 (tag 01KT), p. 42. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

theorem WeilConjectures.Etale.locallyProjective_of_finite_over_spec (K : Type) [Field K] (B : Type) [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] {Z Q : Scheme.{0}} (ζ : Z ⟶ Q) [IsFinite ζ]
    (s : Q ⟶ Spec (.of B)) [IsFinite s] : LocallyProjective K ζ := by sorry
