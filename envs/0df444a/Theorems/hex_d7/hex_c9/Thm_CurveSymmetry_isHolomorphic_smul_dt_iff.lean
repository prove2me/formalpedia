-- Prove2me | Theorems.hex_d7.hex_c9.Thm_CurveSymmetry_isHolomorphic_smul_dt_iff
-- name    : CurveSymmetry.isHolomorphic_smul_dt_iff
-- status  : Proved
-- author  : @carlok
-- created : 2026-10-07T12:41:27.407336+00:00
-- url     : https://prove2.me/theorems/d7c9ee13-824f-4304-923e-caf9245b682d
-- title:
--   Holomorphy criterion for $f\,dt$ on the double cover $w^2=-t(t^m+1)(\alpha t^m+\bar\alpha)$
-- statement:
--   Let $m\ge1$ be an integer and $\alpha\in\mathbb C$ with $\alpha\ne\bar\alpha$. Put $h_\alpha(t)=-t(t^m+1)(\alpha t^m+\bar\alpha)\in\mathbb C[t]$ and let $K_\alpha=\mathbb C(t)[W]/(W^2-h_\alpha(t))$, with $w$ the class of $W$, so that $w^2=h_\alpha(t)$; this is the function field of the double cover of the $t$-line in equation (7) of the note, written with $w=t(t^m+1)Y$. Let $\Omega_{K_\alpha/\mathbb C}$ be its module of Kähler differentials, with universal derivation $d$. For a point $(t_0,w_0)\in\mathbb C^2$ of the affine curve $w^2=h_\alpha(t)$, that is, with $w_0^2=h_\alpha(t_0)$, let $\mathcal O_{(t_0,w_0)}\subset K_\alpha$ be its local ring: the localization of $\mathbb C[t][W]/(W^2-h_\alpha)$ at the maximal ideal of $(t_0,w_0)$, viewed inside $K_\alpha$.
--
--   For the conjugate parameter, $K_{\bar\alpha}$ is built in the same way, with coordinate $s$ and root $w'$, where $w'^2=h_{\bar\alpha}(s)=-s(s^m+1)(\bar\alpha s^m+\alpha)$. Since $h_{\bar\alpha}(0)=0$, the point $(0,0)$ lies on the curve $w'^2=h_{\bar\alpha}(s)$; let $\mathcal O'_{(0,0)}\subset K_{\bar\alpha}$ be its local ring there. Let $\Phi\colon K_\alpha\to K_{\bar\alpha}$ be the isomorphism of $\mathbb C$-algebras with $\Phi(t)=1/s$ and $\Phi(w)=w'\,s^{-(m+1)}$ (the chart at $t=\infty$), and let $\Phi_\ast\colon\Omega_{K_\alpha/\mathbb C}\to\Omega_{K_{\bar\alpha}/\mathbb C}$ be the induced map, $\Phi_\ast(g\,dk)=\Phi(g)\,d\Phi(k)$.
--
--   A differential $\omega\in\Omega_{K_\alpha/\mathbb C}$ is *regular at* a point $(t_0,w_0)$ if $f\in\mathcal O_{(t_0,w_0)}$ whenever $u\in\mathcal O_{(t_0,w_0)}$ generates the maximal ideal of $\mathcal O_{(t_0,w_0)}$ and $\omega=f\,du$ with $f\in K_\alpha$. It is *regular at infinity* if $\Phi_\ast\omega$ is regular, in the same sense, at the point $(0,0)$ of $w'^2=h_{\bar\alpha}(s)$. It is *holomorphic* if it is regular at every point $(t_0,w_0)$ of $w^2=h_\alpha(t)$ and at infinity. The holomorphic differentials form a complex vector subspace $\mathcal H_\alpha\subseteq\Omega_{K_\alpha/\mathbb C}$.
--
--   Then, for every $f\in K_\alpha$,
--
--   $$
--   \begin{aligned}
--   f\,dt\in\mathcal H_\alpha\iff{}& f\in\mathcal O_{(t_0,w_0)}\ \text{for every point with }w_0^2=h_\alpha(t_0)\ne0,\\
--   & f\,w\in\mathcal O_{(t_0,w_0)}\ \text{for every point with }w_0^2=h_\alpha(t_0)=0,\ \text{and}\\
--   & \Phi(f)/w'^{3}\in\mathcal O'_{(0,0)}.
--   \end{aligned}
--   $$
--
--   This turns holomorphy of $f\,dt$, defined through uniformizers, into membership conditions on the coefficient $f$ in explicit local rings, at the finite points and at infinity. It is the criterion through which the differentials $t^i\,dt/w$, $0\le i<m$, are shown to be holomorphic, in the computation of the genus $m$ in Lemma 4.
--
--   **Formalization Note**: the hypotheses $m>0$ and $\alpha\ne\bar\alpha$ are `Fact` instances; $|\alpha|=1$ is not assumed. Holomorphy is defined through the explicit places above (the points $(t_0,w_0)$ and the place over $t=\infty$), which the formalization shows to be all the places of $K_\alpha$.
-- source:
--   C. Perassi, Sharp symmetry bounds for real algebraic curves (note): lemma of the formalization, for Lemma 4, pp. 3-4, https://github.com/carlok/curve-symmetry-lean/blob/d99bc17a1c397956c05d7417de50f9beed56580f/sharp_symmetry_bounds.pdf. Lean: https://github.com/carlok/curve-symmetry-lean/blob/d99bc17a1c397956c05d7417de50f9beed56580f/lean/HolomorphicSpace.lean (C. Perassi)

import Definitions.hex_15.hex_a4.Def_CurveSymmetry_01_RealLoci
import Definitions.hex_26.hex_e6.Def_CurveSymmetry_02_FamilyBasics
import Definitions.hex_2c.hex_10.Def_CurveSymmetry_03_IsometriesAndCharts
import Definitions.hex_47.hex_7a.Def_CurveSymmetry_05_FamilyFunctionField
import Definitions.hex_bf.hex_43.Def_CurveSymmetry_06_QuadraticRing
import Definitions.hex_3f.hex_e7.Def_CurveSymmetry_07_Places
import Definitions.hex_22.hex_1a.Def_CurveSymmetry_08_Differentials
import Definitions.hex_c9.hex_7a.Def_CurveSymmetry_09_Genus
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic

open CurveSymmetry
set_option autoImplicit false
open Polynomial
variable {m : ℕ} {α : ℂ} [hm : Fact (0 < m)] [ha : Fact (α ≠ star α)]

theorem CurveSymmetry.isHolomorphic_smul_dt_iff (f : QuadField (familyH m α)) :
    IsHolomorphic (f • KaehlerDifferential.D ℂ (QuadField (familyH m α))
        (quadT (familyH m α))) ↔
      (∀ (c d : ℂ) (hd : d ^ 2 = (familyH m α).eval c),
          ((familyH m α).eval c ≠ 0 → f ∈ quadLocalRing (familyH m α) c d hd) ∧
          ((familyH m α).eval c = 0 →
            f * AdjoinRoot.root (quadRat (familyH m α)) ∈
              quadLocalRing (familyH m α) c d hd)) ∧
        familyInfinityMap m α f *
            (AdjoinRoot.root (quadRat (familyH m (star α))) ^ 3)⁻¹ ∈
          quadLocalRing (familyH m (star α)) 0 0 (familyH_star_zero_point m α) := by sorry
