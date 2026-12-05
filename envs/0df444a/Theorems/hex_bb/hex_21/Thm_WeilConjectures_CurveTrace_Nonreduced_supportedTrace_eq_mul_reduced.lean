-- Prove2me | Theorems.hex_bb.hex_21.Thm_WeilConjectures_CurveTrace_Nonreduced_supportedTrace_eq_mul_reduced
-- name    : WeilConjectures.CurveTrace.Nonreduced.supportedTrace_eq_mul_reduced
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:17.526154+00:00
-- url     : https://prove2.me/theorems/bb2114f5-e63f-5412-a740-6b8cb9ff3e6d
-- title:
--   The supported trace of a non-reduced model is $d$ times that of the reduced model
-- statement:
--   In the setting of `reduced_geometric_generic_length` (with $pj$ and its reduced version flat of finite presentation, $n$ invertible), on $F=j_{Y!}\mu_{Y,n}$ the supported trace of $(j,p)$ equals $d$ times $\rho$ followed by the supported trace of the reduced model $(j',Q_{\mathrm{red}}\to Q\to P)$.
--   For an open immersion $j:X\to Q$, $j':X_{\mathrm{red}}\to Q_{\mathrm{red}}$ is the reduced open immersion (`reducedOpenMap j`), `reductionRestrictionCoeff` the restriction $H^2(Q,j_!G)\to H^2(Q_{\mathrm{red}},j'_!G|)$ and `reducedModelCoeff` the comparison of coefficients between the models $(j,p)$ and $(j',Q_{\mathrm{red}}\to Q\to P)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 1.1.5 and its proof, pp. 307–309. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Mathlib
import Definitions.hex_18.hex_57.Def_WeilConjectures_CurveTrace_Nonreduced_ReducedTransferCoeff

open WeilConjectures WeilConjectures.CurveTrace WeilConjectures.Etale
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open WeilConjectures.CurveTrace (genericMultiplicity)

theorem WeilConjectures.CurveTrace.Nonreduced.supportedTrace_eq_mul_reduced {k : Type} [Field k] [IsAlgClosed k]
    {X Y Q P : Scheme.{0}} (u : X ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    (h : j ≫ p = u ≫ jY) [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [IrreducibleSpace X] (d : ℕ) (hd : ∀ i, genericMultiplicity X i = d)
    [Flat (reducedOpenMap j ≫ reductionInclusion Q ≫ p)]
    [LocallyOfFinitePresentation (reducedOpenMap j ≫ reductionInclusion Q ≫ p)]
    (n : ℕ) (hn : (n : k) ≠ 0) :
    (supportedTrace j p).app ((shriek jY).obj (mu Y n)) =
      d • (reducedTransferCoeff j p ((shriek jY).obj (mu Y n)) ≫
        (supportedTrace (reducedOpenMap j) (reductionInclusion Q ≫ p)).app ((shriek jY).obj (mu Y n))) := by sorry
