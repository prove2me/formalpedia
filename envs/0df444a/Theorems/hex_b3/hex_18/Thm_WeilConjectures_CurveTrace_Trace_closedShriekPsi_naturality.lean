-- Prove2me | Theorems.hex_b3.hex_18.Thm_WeilConjectures_CurveTrace_Trace_closedShriekPsi_naturality
-- name    : WeilConjectures.CurveTrace.Trace.closedShriekPsi_naturality
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T05:37:29.846349+00:00
-- url     : https://prove2.me/theorems/b31894ff-8713-5464-9e05-1fc3b23aea29
-- title:
--   Naturality of the adjoint closed comparison
-- statement:
--   Let $\bar X\supseteq\bar U$ be an open immersion $\iota$, $i_b:\bar Z\to\bar X$ a closed immersion, $i_p:Z_h\to\bar U$ a closed immersion and $\iota_Z:Z_h\to\bar Z$ an open immersion forming a cartesian square (universe $0$). The map $\iota_!i_{p*}M\to i_{b*}\iota_{Z!}M$ is natural in $M$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Trace
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Xb Ub Zb Zh : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)

theorem WeilConjectures.CurveTrace.Trace.closedShriekPsi_naturality {M M' : SmallEtaleAbelianSheaf Zh} (x : M ⟶ M') :
    (shriek ι).map ((smallEtalePushforward ip).map x) ≫ closedShriekPsi ι ib ip ιZ S1 M' =
      closedShriekPsi ι ib ip ιZ S1 M ≫ (smallEtalePushforward ib).map ((shriek ιZ).map x) := by sorry
