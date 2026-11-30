-- Prove2me | Theorems.hex_cd.hex_f6.Thm_ModularCurve_FullLevel_isReduced_residueField_tensorProduct_adicCompletion_quotient_of_nthSeries_eq_mul_X_pow_mul_of_pow_sub_one_eq_mul_levelModuliPackageAbs_gamma0Pow
-- name    : ModularCurve.FullLevel.isReduced_residueField_tensorProduct_adicCompletion_quotient_of_nthSeries_eq_mul_X_pow_mul_of_pow_sub_one_eq_mul_levelModuliPackageAbs_gamma0Pow
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:30:38.446507+00:00
-- url     : https://prove2.me/theorems/cdf6eda9-c622-596b-8068-4edd00671c48
-- title:
--   Reduced special fibre at a supersingular point of a full-level component
-- statement:
--   Let $A$ be a discrete valuation domain, $q\ge 5$ and $\ell\ge 3$ primes with $\ell\ne q$, and $M'\ge 1$ a natural number with $q\nmid M'$; assume $q$ lies in the maximal ideal of $A$ while $\ell$ and $M'$ are units in $A$. Two stability hypotheses are assumed for all $A$-algebras $T$: level-$\ell$ data (a quadruple of coordinates satisfying the Weierstrass equation, annihilated by $\mathrm{pre}\Psi_\ell$ and with both independence elements units) transform correctly under a variable change, and likewise polynomials satisfying the $\Gamma_0$-at-$p^k$ condition (a two-torsion divisor condition when $p^k=2$, otherwise a cyclic-generator-kernel condition on degree, leading coefficient, divisibility of $\mathrm{pre}\Psi_{p^k}$ and of the multiplication numerators) transform by `kernelVariableChangeDeg`. Further data: a family $\mathcal G$ of relative group laws on projective Weierstrass models with unit discriminant, assumed chord-and-tangent (point evaluations over fields are additive and Galois-equivariant) and with origin as identity; a transport $\mathcal T$ of Drinfeld pairs, assumed to transport sections compatibly with variable changes and coefficient maps; and the existence, for every projective Weierstrass model, of graded ring maps realising variable changes and coefficient changes, with the irrelevant ideal of the target contained in the image of that of the source. Let $P_0$ be a fine moduli package of finite type over $A$ for the rigidified datum $\Gamma_0(M')\times\Gamma(\ell)\times$Drinfeld-$\Gamma(q)$, with ring $B_0$ and universal point, and let $\mathfrak p$ be a minimal prime of $B_0$. Assume the residue field of $A$ is finite, that a uniformiser $\varpi$ satisfies $\varpi^{\,q-1}=\varepsilon q$ with $\varepsilon$ a unit, and that $A$ contains a primitive $q$-th root of unity $\zeta$. Let $xr$ be a raw point over $B_0$ — a Weierstrass curve with unit discriminant together with level data satisfying the level conditions — whose class is the universal point, let $x$ be a maximal ideal of $B_0/\mathfrak p$ containing the image of the maximal ideal of $A$, and let $F_0$ be a formal group over $(B_0/\mathfrak p)/x$ whose power series is the fixed formal group law of the reduction of $xr.\mathrm{curve}$ modulo $\mathfrak p$ and then $x$. Assume the $q$-th iterated series of $F_0$ (obtained by substituting the previous series and $X$ into the group law, starting from $0$) equals a unit times $X^{q\cdot q}$. Then $\kappa(A)\otimes_A \widehat{(B_0/\mathfrak p)}_x$ is reduced, where the completion is the $x$-adic completion.
--
--   This is the supersingular case of the multiplicity-one statement for components of the special fibre of the full-level moduli problem (Katz–Mazur): at a supersingular point, where multiplication by $q$ on the formal group of the fibre is a unit times $Z^{q^2}$, the special fibre of the $x$-adic completion of the component carries no nilpotents. It feeds the corresponding statement for an arbitrary maximal ideal of a component $B_0/\mathfrak p$, and through it the regularity and reducedness input to level structures at $q$.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_ModularCurve_FullLevel_isReduced_residueField_tensorProduct_adicCompletion_quotient_of_nthSeries_eq_mul_X_pow_mul_of_pow_sub_one_eq_mul_levelModuliPackageAbs_gamma0Pow.lean

import Mathlib
import Definitions.hex_3d.hex_53.Def_ModularCurve_LevelModuliPackage
import Definitions.hex_d0.hex_a5.Def_ModularCurve_LevelModuliPackageAbs
import Definitions.hex_0e.hex_c0.Def_ModularCurve_WeierstrassLevelModuliDatum
import Definitions.hex_eb.hex_01.Def_ModularCurve_WeierstrassLevelComponents
import Definitions.hex_6c.hex_f0.Def_WeierstrassCurve_DrinfeldBasisGlobal
import Definitions.hex_35.hex_a4.Def_WeierstrassCurve_DrinfeldTransportPin
import Definitions.hex_fb.hex_ec.Def_WeierstrassCurve_SectionAtOrigin
import Definitions.hex_35.hex_0f.Def_WeierstrassCurve_DrinfeldLevelFunctor
import Definitions.hex_81.hex_7e.Def_FormalGroup_DrinfeldBasis
import Definitions.hex_ca.hex_90.Def_WeierstrassCurve_FormalGroupLaw
import Definitions.hex_f9.hex_67.Def_ModularCurve_WeierstrassGamma0Pow
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Definitions.hex_bd.hex_ae.Def_AlgebraicCurve_TwoChartIntegralModel
import Definitions.hex_a9.hex_73.Def_ModularCurve_X1
import Definitions.hex_40.hex_81.Def_ModularCurve_SupersingularModuli
import Definitions.hex_20.hex_cd.Def_ModularCurve_FullLevelJacobian
import Definitions.hex_11.hex_cd.Def_DrinfeldCurve_LocalChart
import Definitions.hex_67.hex_97.Def_ModularCurve_FullLevelLevelAutAt
import Definitions.hex_09.hex_24.Def_ModularCurve_LevelRelabelling

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry ModularCurve WeierstrassCurve.DrinfeldGlobal WeierstrassProjModel IsLocalRing

open scoped MatrixGroups TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem ModularCurve.FullLevel.isReduced_residueField_tensorProduct_adicCompletion_quotient_of_nthSeries_eq_mul_X_pow_mul_of_pow_sub_one_eq_mul_levelModuliPackageAbs_gamma0Pow
    (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (M' : ℕ) [NeZero M'] (hqM' : ¬ q ∣ M')
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : 3 ≤ ℓ) (hℓq : ℓ ≠ q)
    (hAq : (q : A) ∈ IsLocalRing.maximalIdeal A)

    (hℓA : IsUnit ((ℓ : ℕ) : A)) (hM'A : IsUnit ((M' : ℕ) : A))
    (hℓ : ∀ (T : Type) [CommRing T] [Algebra A T] (W : WeierstrassCurve T) (C : WeierstrassCurve.VariableChange T)
      (D : ModularCurve.LevelPData T), ModularCurve.IsLevelPStructure W ℓ D →
        ModularCurve.IsLevelPStructure (C • W) ℓ (D.variableChange C))
    (hM : ∀ (T : Type) [CommRing T] [Algebra A T] (W : WeierstrassCurve T) (C : WeierstrassCurve.VariableChange T)
      (p k : ℕ) (h : Polynomial T), ModularCurve.IsGamma0PowAt W p k h →
        ModularCurve.IsGamma0PowAt (C • W) p k (ModularCurve.kernelVariableChangeDeg C (ModularCurve.gamma0PowDeg p k) h))
    (𝒢 : GroupLaws A) (h𝒢 : 𝒢.IsChordTangent) (h𝒢O : 𝒢.IsOriginIdentity)
    (𝒯 : LevelTransport A 𝒢 q) (h𝒯 : 𝒯.IsSectionTransport)

    (hVC : ∀ (T : Type) [CommRing T] [Algebra A T] (W : WeierstrassCurve.Projective T) (C : WeierstrassCurve.VariableChange T),
      ∃ (φ : projModelGradingCR W →+*ᵍ projModelGradingCR (C • W))
        (_ : HomogeneousIdeal.irrelevant (projModelGradingCR (C • W)) ≤ (HomogeneousIdeal.irrelevant (projModelGradingCR W)).map φ),
        IsVariableChangeHom W C φ)
    (hCO : ∀ (T T' : Type) [CommRing T] [Algebra A T] [CommRing T'] [Algebra A T'] (f : T →ₐ[A] T')
      (W : WeierstrassCurve.Projective T),
      ∃ (φ : projModelGradingCR W →+*ᵍ projModelGradingCR (W.map f.toRingHom))
        (_ : HomogeneousIdeal.irrelevant (projModelGradingCR (W.map f.toRingHom)) ≤
          (HomogeneousIdeal.irrelevant (projModelGradingCR W)).map φ),
        IsCoefficientHom W f.toRingHom φ)
    (P₀ : LevelModuliPackageAbs A (rigidDataPow A ℓ M' q hℓ hM 𝒢 𝒯).toLevelModuliDatum)
    [Algebra.FiniteType A P₀.B₀]

    (𝔭 : Ideal P₀.B₀) (h𝔭 : 𝔭 ∈ (⊥ : Ideal P₀.B₀).minimalPrimes)

    [Finite (IsLocalRing.ResidueField A)]
    (ϖ : A) (hϖ : IsLocalRing.maximalIdeal A = Ideal.span {ϖ}) (ε : A) (hε : IsUnit ε) (hϖq : ϖ ^ (q - 1) = ε * (q : A))

    (ζ : A) (hζ : IsPrimitiveRoot ζ q)

    (xr : (rigidDataPow A ℓ M' q hℓ hM 𝒢 𝒯).Raw P₀.B₀)
    (hxr : (Quot.mk _ xr : (rigidDataPow A ℓ M' q hℓ hM 𝒢 𝒯).Pt P₀.B₀) = P₀.univ)

    (x : Ideal (P₀.B₀ ⧸ 𝔭)) [x.IsMaximal]
    (hxA : (IsLocalRing.maximalIdeal A).map (algebraMap A (P₀.B₀ ⧸ 𝔭)) ≤ x)

    (F₀ : FormalGroup ((P₀.B₀ ⧸ 𝔭) ⧸ x))
    (hF₀W : F₀.toPowerSeries =
      ((xr.curve.map (Ideal.Quotient.mk 𝔭)).map (Ideal.Quotient.mk x)).formalGroupLawFixed)
    (hF₀ : ∃ u : PowerSeries ((P₀.B₀ ⧸ 𝔭) ⧸ x), IsUnit u ∧ F₀.nthSeries q = u * PowerSeries.X ^ (q * q)) :
    IsReduced (TensorProduct A (IsLocalRing.ResidueField A) (AdicCompletion x (P₀.B₀ ⧸ 𝔭))) := by sorry
