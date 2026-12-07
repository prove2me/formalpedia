-- Prove2me | Theorems.hex_5a.hex_fd.Thm_WeilConjectures_CurveTrace_Trace_closedShriekPhiAb_coh
-- name    : WeilConjectures.CurveTrace.Trace.closedShriekPhiAb_coh
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:57:38.710304+00:00
-- url     : https://prove2.me/theorems/5afd6ac2-e089-5b42-abba-cf7a074cd9d2
-- title:
--   The closed comparison is compatible with Frobenius-type maps, abelian sheaves
-- statement:
--   Let $\bar X\supseteq\bar U$ be an open immersion $\iota$, $i_b:\bar Z\to\bar X$ a closed immersion, $i_p:Z_h\to\bar U$ a closed immersion and $\iota_Z:Z_h\to\bar Z$ an open immersion forming a cartesian square (universe $0$), together with self-maps $\sigma$, $\sigma_Z$, $F$, $F_Z$ making the relevant squares cartesian and compatible with $\pi:\bar U\to U$, $\pi_Z:Z_h\to Z$. For $G$ on $Z_{ét}$, $\sigma^{*}$ of `closedShriekPhiAb` followed by base change and the Frobenius-type map on the target equals the Frobenius-type map on the source followed by `closedShriekPhiAb`.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 1 and 2: additivity of $\mathrm{Tr}(\pi^*_X|R\Gamma_c)$ along $0\to j_!j^{-1}K\to K\to i_*i^{-1}K\to0$ for a closed complement, and the case of dimension $0$, p. 19. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Trace
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Xb Ub Zb Zh : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)
variable (σ : Xb ⟶ Xb) (σZ : Zb ⟶ Zb) (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ) (Hib : IsPullback σZ ib ib σ)
  (H' : IsPullback FZ ip ip F)
variable {Z U : Scheme.{0}} (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)
variable (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)
set_option maxHeartbeats 400000
include H'

theorem WeilConjectures.CurveTrace.Trace.closedShriekPhiAb_coh (G : SmallEtaleAbelianSheaf Z) :
    (smallEtalePullback σ).map (closedShriekPhiAb ι ib ip ιZ S1 iZ π πZ H G) ≫
        (bcMap Hib).app ((shriek ιZ).obj ((smallEtalePullback πZ).obj G)) ≫
        (smallEtalePushforward ib).map (closedShriekBetaAb ιZ σZ FZ HιZ πZ hπZ G) =
      closedShriekBetaAb ι σ F Hι π hπ ((smallEtalePushforward iZ).obj G) ≫
        closedShriekPhiAb ι ib ip ιZ S1 iZ π πZ H G := by sorry
