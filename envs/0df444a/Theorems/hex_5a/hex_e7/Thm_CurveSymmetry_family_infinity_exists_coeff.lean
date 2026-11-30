-- Prove2me | Theorems.hex_5a.hex_e7.Thm_CurveSymmetry_family_infinity_exists_coeff
-- name    : CurveSymmetry.family_infinity_exists_coeff
-- status  : Proved
-- author  : @carlok
-- created : 2026-10-07T12:42:44.95913+00:00
-- url     : https://prove2.me/theorems/5ae73918-942d-4d33-a747-13b3c796a060
-- title:
--   If $dx$ spans the differentials of $K_\alpha$, every differential of $K_\alpha$ is $f\,dx$
-- statement:
--   Let $m\ge1$ be an integer and $\alpha\in\mathbb C$ with $\alpha\ne\overline\alpha$, and put $h_\alpha(t)=-t(t^m+1)(\alpha t^m+\overline\alpha)\in\mathbb C[t]$. Let $K_\alpha=\mathbb C(t)[W]/(W^2-h_\alpha)$ be the function field of the double cover $w^2=h_\alpha(t)$, where $t$ and $w$ denote the classes of $t$ and $W$; in the setting of the note this is the function field of $V_\alpha$, read in the chart of equation (7) with $w=t(t^m+1)Y$. Write $\Omega_{K_\alpha/\mathbb C}$ for the $K_\alpha$-vector space of Kähler differentials of $K_\alpha$ over $\mathbb C$ and $dx$ for the differential of $x\in K_\alpha$.
--
--   Let $x\in K_\alpha$ be such that $dx$ spans $\Omega_{K_\alpha/\mathbb C}$ as a $K_\alpha$-vector space, $K_\alpha\,dx=\Omega_{K_\alpha/\mathbb C}$. Then for every $\omega\in\Omega_{K_\alpha/\mathbb C}$ there is $f\in K_\alpha$ with
--   $$\omega=f\,dx.$$
--
--   It is meant for an element $x$ of the valuation ring of the place over $t=\infty$ that the chart at infinity sends to a uniformizer of the corresponding point place of the conjugate cover: every differential then has a coefficient against $dx$. It belongs to the local study of differentials that the formalization carries out for the genus clause of Lemma 4 of the note (the normalization of $V_\alpha$ has genus $m$).
--
--   **Formalization Note**: the hypotheses $m\ge1$ and $\alpha\ne\overline\alpha$ are `Fact` instances; the condition $|\alpha|=1$ of the note is not assumed.
-- source:
--   C. Perassi, Sharp symmetry bounds for real algebraic curves (note): lemma of the formalization, for Lemma 4, pp. 3-4, https://github.com/carlok/curve-symmetry-lean/blob/d99bc17a1c397956c05d7417de50f9beed56580f/sharp_symmetry_bounds.pdf. Lean: https://github.com/carlok/curve-symmetry-lean/blob/d99bc17a1c397956c05d7417de50f9beed56580f/lean/InfinityDifferentials.lean (C. Perassi)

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

theorem CurveSymmetry.family_infinity_exists_coeff {x : QuadField (familyH m α)}
    (hx : Submodule.span (QuadField (familyH m α))
      {KaehlerDifferential.D ℂ (QuadField (familyH m α)) x} = ⊤)
    (ω : Ω[QuadField (familyH m α)⁄ℂ]) :
    ∃ f : QuadField (familyH m α),
      ω = f • KaehlerDifferential.D ℂ (QuadField (familyH m α)) x := by sorry
