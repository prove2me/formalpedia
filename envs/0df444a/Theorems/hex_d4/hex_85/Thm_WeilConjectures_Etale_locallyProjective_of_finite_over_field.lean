-- Prove2me | Theorems.hex_d4.hex_85.Thm_WeilConjectures_Etale_locallyProjective_of_finite_over_field
-- name    : WeilConjectures.Etale.locallyProjective_of_finite_over_field
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:40.729443+00:00
-- url     : https://prove2.me/theorems/d4859f30-1548-5186-9590-be38e6679f25
-- title:
--   A finite morphism between schemes finite over a field is locally projective
-- statement:
--   Let $K$ be a field, $s:Q\to\operatorname{Spec}K$ finite and $\zeta:Z\to Q$ finite. Then $\zeta$ is locally projective over $K$ (`LocallyProjective K ζ`).
--   `LocallyProjective K p` means that, locally on the target, $p$ is a closed subscheme of a projective space over the spectrum of a finitely generated $K$-algebra.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.45.16 (tag 0B3I, a finite morphism is projective), p. 108; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.45.5 (tag 01WK, composition of finite morphisms), p. 107; Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.21.11 (tag 01KT), p. 42. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

theorem WeilConjectures.Etale.locallyProjective_of_finite_over_field (K : Type) [Field K] {Z Q : Scheme.{0}} (ζ : Z ⟶ Q) [IsFinite ζ]
    (s : Q ⟶ Spec (.of K)) [IsFinite s] : LocallyProjective K ζ := by sorry
