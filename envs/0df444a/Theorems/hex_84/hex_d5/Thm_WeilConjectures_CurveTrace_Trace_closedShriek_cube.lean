-- Prove2me | Theorems.hex_84.hex_d5.Thm_WeilConjectures_CurveTrace_Trace_closedShriek_cube
-- name    : WeilConjectures.CurveTrace.Trace.closedShriek_cube
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:10.902354+00:00
-- url     : https://prove2.me/theorems/84d5934d-689e-5f3b-be49-8c4a37e32f02
-- title:
--   A cube of base change isomorphisms for extension by zero
-- statement:
--   Let $\bar X\supseteq\bar U$ be an open immersion $\iota$, $i_b:\bar Z\to\bar X$ a closed immersion, $i_p:Z_h\to\bar U$ a closed immersion and $\iota_Z:Z_h\to\bar Z$ an open immersion forming a cartesian square (universe $0$), with self-maps forming cartesian squares. For $A$ on $\bar U$, the two ways around the cube of base change isomorphisms for $\iota_!$ along $i_b$, $\sigma$, $\sigma_Z$ and $F$ agree.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.5 (tag 03S6): extension by zero commutes with base change, p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit

open WeilConjectures WeilConjectures.CurveTrace
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Xb Ub Zb Zh : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)
variable (σ : Xb ⟶ Xb) (σZ : Zb ⟶ Zb) (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ) (Hib : IsPullback σZ ib ib σ)
  (H' : IsPullback FZ ip ip F)
set_option maxHeartbeats 400000

theorem WeilConjectures.CurveTrace.Trace.closedShriek_cube (A : SmallEtaleAbelianSheaf Ub) :
    (smallEtalePullbackComp ib σ).inv.app ((shriek ι).obj A) ≫
        eqToHom (congrArg (fun d => (smallEtalePullback d).obj ((shriek ι).obj A)) Hib.w.symm) ≫
        (smallEtalePullbackComp σZ ib).hom.app ((shriek ι).obj A) ≫
        (smallEtalePullback σZ).map
          ((ParallelComponents.Pasting.shriekCartesianIso ι ib ip ιZ S1).hom.app A) ≫
        (ParallelComponents.Pasting.shriekCartesianIso ιZ σZ FZ ιZ HιZ).hom.app
          ((smallEtalePullback ip).obj A) =
      (smallEtalePullback ib).map
          ((ParallelComponents.Pasting.shriekCartesianIso ι σ F ι Hι).hom.app A) ≫
        (ParallelComponents.Pasting.shriekCartesianIso ι ib ip ιZ S1).hom.app
          ((smallEtalePullback F).obj A) ≫
        (shriek ιZ).map ((smallEtalePullbackComp ip F).inv.app A ≫
          eqToHom (congrArg (fun d => (smallEtalePullback d).obj A) H'.w.symm) ≫
          (smallEtalePullbackComp FZ ip).hom.app A) := by sorry
