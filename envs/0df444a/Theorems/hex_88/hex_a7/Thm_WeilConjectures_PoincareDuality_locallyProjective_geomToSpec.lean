-- Prove2me | Theorems.hex_88.hex_a7.Thm_WeilConjectures_PoincareDuality_locallyProjective_geomToSpec
-- name    : WeilConjectures.PoincareDuality.locallyProjective_geomToSpec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T13:06:02.168071+00:00
-- url     : https://prove2.me/theorems/88a7a5c5-7b02-531e-ba2f-7ac076551321
-- title:
--   A projective variety over a finite field is locally projective over the algebraic closure
-- statement:
--   Let $k$ be a finite field and $f:Y\to\operatorname{Spec}k$ projective: $f$ factors as a closed immersion $Y\to\mathbb P^N_k$ followed by the structure morphism. Then the base change $Y_{\bar k}\to\operatorname{Spec}\bar k$ to an algebraic closure $\bar k$ is locally projective in the sense of `LocallyProjective` (the hypothesis of the trace constructions over an algebraically closed field).
-- source:
--   Elementary (closed immersions are stable under base change); no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

theorem WeilConjectures.PoincareDuality.locallyProjective_geomToSpec {k : Type} [Field k] [Finite k] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) (hproj : WeilConjectures.IsProjectiveOver k f) :
    TraceFormula.Additivity.LocallyProjective (AlgebraicClosure k) (geomToSpec f) := by sorry
