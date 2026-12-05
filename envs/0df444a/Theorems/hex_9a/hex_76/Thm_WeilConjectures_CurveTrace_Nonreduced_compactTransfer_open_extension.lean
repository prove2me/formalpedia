-- Prove2me | Theorems.hex_9a.hex_76.Thm_WeilConjectures_CurveTrace_Nonreduced_compactTransfer_open_extension
-- name    : WeilConjectures.CurveTrace.Nonreduced.compactTransfer_open_extension
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:18.130152+00:00
-- url     : https://prove2.me/theorems/9a763a36-9931-50bc-b096-502b41f6c393
-- title:
--   The transfer commutes with extension by zero from an open subset
-- statement:
--   Let $k$ be algebraically closed, $u:X\to Y$, $j_Y:Y\to P$ open, $j:X\to Q$ open, $p:Q\to P$ finite with $pj=j_Yu$ flat of finite presentation, $U\subset X$ open, $n$ invertible (with the relevant coefficient maps isomorphisms). For $w\in H^2_c(U,\mu_n)$, the transfer of $(j,p)$ applied to $\kappa^{-1}$ of the extension of $w$ to $X$ equals the transfer of $(jU,p)$ applied to $\kappa_U^{-1}w$.
--   `compactTransfer j p F` is the transfer $H^2(Q,j_!(pj)^*F)\to H^2(P,F)$ induced in degree $2$ by the supported trace of the open-in-finite model $(j,p)$ (SGA 4, Exp. XVII, 6.2.3).
--   `q2OpenSheafMap u j n` is the inclusion $(ju)_!\mu_n\to j_!\mu_n$ of compactly supported Kummer coefficients along an open immersion $u$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3 (Var 1), pp. 263–264; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.4–1.1.5, pp. 307–309. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Mathlib
import Definitions.hex_e2.hex_6c.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenSheafMap

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)

theorem WeilConjectures.CurveTrace.Nonreduced.compactTransfer_open_extension {k : Type} [Field k] [IsAlgClosed k] {X Y Q P : Scheme.{0}}
    (u : X ⟶ Y) (jY : Y ⟶ P) [IsOpenImmersion jY] (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    (h : j ≫ p = u ≫ jY) [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (U : X.Opens) (hU : (U.ι ≫ j) ≫ p = (U.ι ≫ u) ≫ jY)
    [Flat ((U.ι ≫ j) ≫ p)] [LocallyOfFinitePresentation ((U.ι ≫ j) ≫ p)]
    (c : P ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) [IsIso (muRestriction U.ι n)]
    [IsIso (transferCoeff u jY j p h n)] [IsIso (transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU n)]
    (w : HcTwo (U.ι ≫ j) n) :
    compactTransfer j p ((shriek jY).obj (mu Y n))
        ((compactH j 2).map (inv (transferCoeff u jY j p h n)) (Sheaf.H.map (q2OpenSheafMap U.ι j n) 2 w)) =
      compactTransfer (U.ι ≫ j) p ((shriek jY).obj (mu Y n))
        ((compactH (U.ι ≫ j) 2).map (inv (transferCoeff (U.ι ≫ u) jY (U.ι ≫ j) p hU n)) w) := by sorry
