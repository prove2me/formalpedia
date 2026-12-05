-- Prove2me | Theorems.hex_91.hex_a0.Thm_WeilConjectures_Etale_locallyProjective_of_finite_to_P1
-- name    : WeilConjectures.Etale.locallyProjective_of_finite_to_P1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:18.082241+00:00
-- url     : https://prove2.me/theorems/91a03298-adec-580a-b482-7a013fcf901d
-- title:
--   A finite morphism to $\mathbb P^1_K$ is locally projective
-- statement:
--   Let $K$ be a field and $p:P\to\mathbb P^1_K$ a finite morphism. Then $p$ is locally projective over $K$ (on the two standard affine charts).
-- source:
--   Auxiliary step, of this formalization, in the proof of “On the fibre over $\operatorname{Spec}K$, the line chart trace is the transfer followed by the trace of the line”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4–5.1.8, pp. 215–219, and 6.2.3, pp. 263–264; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.5–1.1.7, pp. 307–310. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.locallyProjective_of_finite_to_P1 {K : Type} [Field K] {P : Scheme.{0}} (p : P ⟶ P1 K)
    [IsFinite p] : LocallyProjective K p := by sorry
