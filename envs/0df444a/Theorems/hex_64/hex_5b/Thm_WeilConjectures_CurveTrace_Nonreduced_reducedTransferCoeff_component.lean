-- Prove2me | Theorems.hex_64.hex_5b.Thm_WeilConjectures_CurveTrace_Nonreduced_reducedTransferCoeff_component
-- name    : WeilConjectures.CurveTrace.Nonreduced.reducedTransferCoeff_component
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:33.982386+00:00
-- url     : https://prove2.me/theorems/645b2137-3a16-5d67-8b8e-fbb8bb7cfea5
-- title:
--   Restriction to the reduced model preserves the supported stalk components
-- statement:
--   Let $j:X\to Q$ be an open immersion, $p:Q\to P$ finite, $\Omega$ algebraically closed, $s:\operatorname{Spec}\Omega\to P$, $F$ a sheaf on $P$ and $t$ a point of the geometric fibre of $pj$ over $s$. The stalk at $s$ of the restriction to the reduced model (`reducedTransferCoeff j p F`) followed by the component of the reduced model at the corresponding point $t_{\mathrm{red}}$ equals the component of $(j,p)$ at $t$.
--   `supportedStalkComponent j p s F t` is the component, indexed by a point $t$ of the geometric fibre of $pj$ over $s$, of the stalk at $s$ of $p_*j_!(pj)^*F$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.2–6.2.3, pp. 262–264; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 59.45.2 (tag 04DZ), p. 65. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_33.hex_c1.Def_WeilConjectures_CurveTrace_Nonreduced_ReducedTransferCoeffHeavy
import Mathlib

open WeilConjectures WeilConjectures.CurveTrace WeilConjectures.Etale
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat

theorem WeilConjectures.CurveTrace.Nonreduced.reducedTransferCoeff_component {X Q P : Scheme.{0}} (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P)
    [IsFinite p] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ P) (F : SmallEtaleAbelianSheaf P)
    (t : FibPt (j ≫ p) s) :
    (Scheme.pointSmallEtale s).sheafFiber.map (reducedTransferCoeff j p F) ≫
        supportedStalkComponent (reducedOpenMap j) (reductionInclusion Q ≫ p) s F
          ⟨(reducedFibPtEquiv j p s t).val ≫ reducedOpenMap j, by
            rw [Category.assoc, (reducedFibPtEquiv j p s t).property]⟩ =
      supportedStalkComponent j p s F ⟨t.val ≫ j, by rw [Category.assoc, t.property]⟩ := by sorry
