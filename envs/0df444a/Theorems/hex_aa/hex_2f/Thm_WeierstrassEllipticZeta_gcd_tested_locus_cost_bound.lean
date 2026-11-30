-- Prove2me | Theorems.hex_aa.hex_2f.Thm_WeierstrassEllipticZeta_gcd_tested_locus_cost_bound
-- name    : WeierstrassEllipticZeta.gcd_tested_locus_cost_bound
-- status  : Open
-- author  : @tomasz
-- created : 2026-09-22T17:14:33.803424+00:00
-- url     : https://prove2.me/theorems/aa2fcba7-944a-414e-b9df-82c4f489201c
-- title:
--   A.1 cost bound with line intercepts replaced by GCD degree tests
-- statement:
--   This is the remaining A.1 geometric cost bound after replacing each line-intercept witness by an exact positive-degree GCD test.
--
--   Keep every hypothesis, quantifier and numerical constant of fibre_enumerated_locus_cost_bound: the elliptic sigma differential data, entire regularized projective coordinates, nonvanishing coordinate vector, true quasiperiod map and stabilizing cap B. The required positive real constant C is uniform in positive m,n,U, finite X containing zero and eligible Q. Assume the diagonal pullback is nonzero and the normalized analytic order is at least 3U+1 on X+X+X in every valid chart.
--
--   Let K be the bounded closed period region, and let Z be any finite set containing exactly its valid whole-fibre coordinates, as in the parent. Choose a GCDAnchorCandidate: the origin, a whole fibre indexed by Z, or a period-pair line slope with b in K satisfying positive natural degree of lineAnchorGCD. The line branch no longer asks for an intercept. Also choose a chart index c and z in X+X+X with nonzero chart denominator and prove the same bound k*E<=C*(d(m)+1)*n^2 for the candidate class count k and canonical capped chart cost E.
--
--   The complete GCD theorem proves that the degree is at most n and that positive degree is equivalent to the existence of a tested intercept. Its exact candidate equivalence proves both directions between the immediate frontiers, with the same candidate, class count, degree, chart point, chart cost and C. The line coordinate b can still vary continuously, and the uniform cost estimate remains Open.
-- source:
--   Derived GCD criterion for line anchors in the A.1 frontier https://prove2.me/theorems/0d893d2a-f5ba-4f36-a984-39565ad59d87. For fixed b and slope alpha, take the GCD of the intercept slices F(j,b,alpha*j+beta), j=0,...,m+n, with the existing zero-obstruction case assigned zero. The exact tested intercept set equals its distinct root set. The GCD divides the nonzero obstruction, so its degree is at most n. The fundamental theorem of algebra makes positive degree equivalent to existence of a tested intercept. Primary pinned sources: Finset.dvd_gcd_iff and Finset.gcd_dvd, https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/GCDMonoid/Finset.lean; Polynomial.mem_roots and Polynomial.card_roots', https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Roots.lean; and Complex.exists_root, https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Polynomial/Basic.lean. The cost frontier replaces its chosen intercept by the positive-degree test, preserving the exact candidate, coordinate, class count, degree, chart point, chart cost and C. This is a derived supporting criterion. Mission context: the elementary line case in Appendix A of Senthil Kumar K (2026), Algebraic independence of values of Weierstrass elliptic and zeta functions, https://www.cambridge.org/core/journals/proceedings-of-the-edinburgh-mathematical-society/article/algebraic-independence-of-values-of-weierstrass-elliptic-and-zeta-functions/E91A8EEEB1F63536D95D1DE7D7DD47E2#app1. Line coordinates remain potentially continuous. The existing degree-n bound and integer-search bound are unchanged; the global geometric cost estimate remains Open. No numerical root-finding algorithm is claimed.

import Definitions.hex_e5.hex_cd.Def_WeierstrassEllipticZeta_LineAnchorGCD
import Definitions.hex_f7.hex_eb.Def_WeierstrassEllipticZeta_FibreEnumeratedAnchors
import Mathlib.Algebra.Module.ZLattice.Basic
import Definitions.hex_5f.hex_33.Def_WeierstrassEllipticZeta_FiniteAnchorCandidates
import Definitions.hex_e0.hex_2d.Def_WeierstrassEllipticZeta_FiniteLocusCandidates
import Mathlib.RingTheory.MvPolynomial.Groebner
import Definitions.hex_85.hex_05.Def_WeierstrassEllipticZeta_ElementaryLocusSamples
import Definitions.hex_94.hex_93.Def_WeierstrassEllipticZeta_ElementaryLoci
import Definitions.hex_28.hex_0c.Def_WeierstrassEllipticZeta_CanonicalChartCost
import Definitions.hex_a0.hex_7c.Def_WeierstrassEllipticZeta_SectionJetEvaluation
import Definitions.hex_e1.hex_36.Def_TranscendenceTheory_PolynomialQuotientDegreeFiltration
import Definitions.hex_5e.hex_ef.Def_WeierstrassEllipticZeta_FiniteJetChartIdeals
import Definitions.hex_cb.hex_ae.Def_WeierstrassEllipticZeta_PunctualChartIdeals
import Definitions.hex_c4.hex_88.Def_WeierstrassEllipticZeta_FiniteChartZeroLocus
import Definitions.hex_ed.hex_ad.Def_WeierstrassEllipticZeta_ChartQuotientMultiplicity
import Definitions.hex_18.hex_3f.Def_TranscendenceTheory_FiniteAlgebraMultiplicityModel
import Definitions.hex_57.hex_51.Def_WeierstrassEllipticZeta_FirstChartSections
import Definitions.hex_70.hex_92.Def_WeierstrassEllipticZeta_CappedChartJets
import Definitions.hex_5a.hex_16.Def_WeierstrassEllipticZeta_FiniteChartJets
import Definitions.hex_e7.hex_48.Def_WeierstrassEllipticZeta_CubicChartBase
import Definitions.hex_72.hex_03.Def_WeierstrassEllipticZeta_FirstCubicChartBase
import Definitions.hex_b9.hex_8b.Def_WeierstrassEllipticZeta_GlobalChartBase
import Definitions.hex_70.hex_c3.Def_WeierstrassEllipticZeta_ChartOrbitBase
import Definitions.hex_20.hex_17.Def_WeierstrassEllipticZeta_ChartSelectionData
import Definitions.hex_8f.hex_81.Def_WeierstrassEllipticZeta_ChartProlongationData
import Definitions.hex_d4.hex_2d.Def_WeierstrassEllipticZeta_ChartPrimeMultiplicityData
import Definitions.hex_7f.hex_7e.Def_TranscendenceTheory_AnalyticOrbitMultiplicityData
import Definitions.hex_51.hex_f0.Def_TranscendenceTheory_MinimalPrimeMultiplicityData
import Definitions.hex_ef.hex_53.Def_TranscendenceTheory_IsolatedComponentMultiplicityData
import Definitions.hex_a6.hex_61.Def_TranscendenceTheory_PrimeMultiplicityData
import Definitions.hex_2c.hex_6d.Def_TranscendenceTheory_DifferentialMultiplicity
import Definitions.hex_5d.hex_0b.Def_TranscendenceTheory_LinearTranslationStabilizer
import Definitions.hex_60.hex_63.Def_TranscendenceTheory_GraphQuotientExtension
import Mathlib.Analysis.Analytic.Order
import Definitions.hex_14.hex_cc.Def_WeierstrassEllipticZeta_SigmaDifferential
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Set.Card

open WeierstrassEllipticZeta
open scoped Pointwise
open TranscendenceTheory

open scoped Classical

theorem WeierstrassEllipticZeta.gcd_tested_locus_cost_bound
    (L : PeriodPair) (D : EllipticSigmaDifferentialData L)
    (S : Fin 5 → ℂ → ℂ)
    (hS : ∀ j, AnalyticOnNhd ℂ (S j) Set.univ)
    (hS_value : ∀ z : ℂ, z ∉ L.lattice → ∀ j : Fin 5,
      S j z = D.sigma z ^ 3 * ![1, L.weierstrassP z, L.derivWeierstrassP z,
        weierstrassZeta L z,
        L.derivWeierstrassP z * weierstrassZeta L z + 2 * L.weierstrassP z ^ 2] j)
    (hS_ne : ∀ z : ℂ, ∃ j : Fin 5, S j z ≠ 0)
    (η : L.lattice →ₗ[ℤ] ℂ)
    (hη : ∀ ω : L.lattice, η ω = zetaQuasiPeriod L ω)
    (B : ℕ → ℕ)
    (hB : ∀ (m n : ℕ) (Q : MvPolynomial (Fin 7) ℂ),
      (∀ d ∈ Q.support, d 0 + d 1 = m ∧ d 2 + d 3 + d 4 + d 5 + d 6 = n) →
      ∀ (c : Fin 2) (T : ℕ), extensionChartJetIdeal L Q c T =
        extensionChartJetIdeal L Q c (min T (B (m + 2 * n)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n U : ℕ,
      1 ≤ m → 1 ≤ n → 1 ≤ U → ∀ X : Finset ℂ,
      0 ∈ X → ∀ Q : MvPolynomial (Fin 7) ℂ,
        (∀ d ∈ Q.support, d 0 + d 1 = m ∧
          d 2 + d 3 + d 4 + d 5 + d 6 = n) →
        (fun z : ℂ => MvPolynomial.eval
          ![1, z, S 0 z, S 1 z, S 2 z, S 3 z, S 4 z] Q) ≠ 0 →
        (∀ v ∈ X + X + X, ∀ j : Fin 5, S j v ≠ 0 →
          ((3 * U + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt
            (fun z : ℂ => MvPolynomial.eval
              ![1, z, S 0 z / S j z, S 1 z / S j z,
                S 2 z / S j z, S 3 z / S j z, S 4 z / S j z] Q) v) →
        ∀ Z : Finset ℂ,
          (∀ b : ℂ, b ∈ Z ↔
            (b ∈ L.basis.parallelepiped ∧ ‖b‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖) ∧
              () ∈ fibreAnchorChoices S Q m n b) →
          ∃ a : GCDAnchorCandidate L.lattice η X S Q m n
            {b : ℂ | b ∈ L.basis.parallelepiped ∧ ‖b‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖} Z,
          ∃ (c : Fin 2) (z : ℂ), z ∈ X + X + X ∧
            S (extensionChartDenominator c) z ≠ 0 ∧
            (((X.image (elementaryPeriodKernel L.lattice η
              (candidateLocusShape L.lattice η X
                (gcdAnchorLocus L.lattice η X S Q m n
                  {b : ℂ | b ∈ L.basis.parallelepiped ∧ ‖b‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖} Z a))).mkQ).card *
              cappedChartCost L S Q (B (m + 2 * n)) U c z : ℕ) : ℝ) ≤
              C * (((elementaryDegree (candidateLocusShape L.lattice η X
                (gcdAnchorLocus L.lattice η X S Q m n
                  {b : ℂ | b ∈ L.basis.parallelepiped ∧ ‖b‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖} Z a)) m + 1) *
                n ^ 2 : ℕ) : ℝ) := by sorry
