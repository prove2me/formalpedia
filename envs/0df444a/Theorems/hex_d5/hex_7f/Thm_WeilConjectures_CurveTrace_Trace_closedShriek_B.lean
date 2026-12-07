-- Prove2me | Theorems.hex_d5.hex_7f.Thm_WeilConjectures_CurveTrace_Trace_closedShriek_B
-- name    : WeilConjectures.CurveTrace.Trace.closedShriek_B
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T05:37:28.991152+00:00
-- url     : https://prove2.me/theorems/d57f6231-97d7-5de4-bebd-05d9208b1056
-- title:
--   The adjoint closed comparison commutes with base change along self-maps
-- statement:
--   Let $\bar X\supseteq\bar U$ be an open immersion $\iota$, $i_b:\bar Z\to\bar X$ a closed immersion, $i_p:Z_h\to\bar U$ a closed immersion and $\iota_Z:Z_h\to\bar Z$ an open immersion forming a cartesian square (universe $0$), with self-maps forming cartesian squares. For $M$ on $Z_h$, $\sigma^{*}$ of $\iota_!i_{p*}M\to i_{b*}\iota_{Z!}M$, followed by base change for $i_b$ and for $\iota_{Z!}$, equals base change for $\iota_!$ and $i_p$ followed by the comparison for $F_Z^{*}M$.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.5 (tag 03S6): extension by zero commutes with base change, p. 115. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959): finite pushforward commutes with arbitrary base change, p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
variable (σ : Xb ⟶ Xb) (σZ : Zb ⟶ Zb) (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ) (Hib : IsPullback σZ ib ib σ)
  (H' : IsPullback FZ ip ip F)
set_option maxHeartbeats 400000

theorem WeilConjectures.CurveTrace.Trace.closedShriek_B (M : SmallEtaleAbelianSheaf Zh) :
    (smallEtalePullback σ).map (closedShriekPsi ι ib ip ιZ S1 M) ≫ (bcMap Hib).app ((shriek ιZ).obj M) ≫
        (smallEtalePushforward ib).map
          ((ParallelComponents.Pasting.shriekCartesianIso ιZ σZ FZ ιZ HιZ).hom.app M) =
      (ParallelComponents.Pasting.shriekCartesianIso ι σ F ι Hι).hom.app
          ((smallEtalePushforward ip).obj M) ≫
        (shriek ι).map ((bcMap H').app M) ≫
        closedShriekPsi ι ib ip ιZ S1 ((smallEtalePullback FZ).obj M) := by sorry
