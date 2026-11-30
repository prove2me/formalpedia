-- Prove2me | Theorems.hex_c4.hex_07.Thm_WeierstrassEllipticZeta_stabilizer_global_chart_base_degree_budget
-- name    : WeierstrassEllipticZeta.stabilizer_global_chart_base_degree_budget
-- status  : Open
-- author  : @tomasz
-- created : 2026-09-20T21:23:11.841639+00:00
-- url     : https://prove2.me/theorems/c40717e7-9ddc-4ec7-8713-c5660fcf5c36
-- title:
--   Stabilizer degree budget for common global chart ideals
-- statement:
--   Fix a complex period pair with lattice $\Lambda$, its canonical Weierstrass functions, normalized entire sigma differential data, and five entire projective coordinates with no common zero satisfying
--
--   $$
--   S(z)=\sigma(z)^3\bigl(1,\wp(z),\wp'(z),\zeta(z),\wp'(z)\zeta(z)+2\wp(z)^2\bigr)
--   \qquad(z\notin\Lambda).
--   $$
--
--   Let $\eta:\Lambda\to\mathbb C$ be the integer-linear quasiperiod map. Put
--
--   $$
--   G=\mathbb C\times\bigl(\mathbb C^2/\{(\omega,-\eta(\omega)):\omega\in\Lambda\}\bigr),
--   \quad q(v)=(v_0,[(v_1,v_2)]),\quad\phi(z)=(z,[(z,0)]).
--   $$
--
--   There is a constant $C>0$, depending only on these fixed data, with the following property. Let $m,n,U\ge1$, let $X\subset\mathbb C$ be finite with $0\in X$, and let $Q$ be bihomogeneous of bidegree $(m,n)$ in its first two and last five variables. Define
--
--   $$
--   \mathcal F_Q(t,z,u)=Q\bigl(1,t,S_0(z),S_1(z),S_2(z),S_3(z)+uS_0(z),S_4(z)+uS_2(z)\bigr).
--   $$
--
--   Assume $z\mapsto\mathcal F_Q(z,z,0)$ is not identically zero. At each $x\in X+X+X$ and in every available chart $S_j(x)\ne0$, assume the function
--
--   $$
--   z\mapsto Q\bigl(1,z,S_0(z)/S_j(z),\ldots,S_4(z)/S_j(z)\bigr)
--   $$
--
--   has analytic order at least $3U+1$ at $x$.
--
--   Then there are a nonempty locus $W\subseteq\mathbb C^3$ on which $\mathcal F_Q$ vanishes, an integer $0\le b\le2$, and nonnegative integers $e_c$ indexed by $G/H_W$ with the following properties. Here
--
--   $$
--   V_W=\{v:\ w+tv\in W\text{ for every }w\in W,\ t\in\mathbb C\},
--   \quad H_W=q(V_W),\quad Z=\{\phi(x)+H_W:x\in X\}.
--   $$
--
--   For every $c\in Z$, choose a chart index $j_c\in\{0,1\}$ and a point $z_c\in X+X+X$ in that chart. The denominators are $S_0$ for chart zero and $S_2$ for chart one; the chosen denominator at $z_c$ must be nonzero.
--
--   Use the fixed ring $A=\mathbb C[T,X_1,X_2,X_3]$. In chart zero write its coordinates $(t,x,y,u)$ and in chart one $(t,a,b,h)$. Define the normalized polynomials
--
--   $$Q_0(t,x,y,u)=Q(1,t,1,x,y,u,yu+2x^2),\qquad
--   Q_1(t,a,b,h)=Q(1,t,a,b,1,ah-2b^2,h).$$
--
--   The corresponding orbit coordinates are
--
--   $$v_0(z)=(z,S_1/S_0,S_2/S_0,S_3/S_0),\qquad
--   v_1(z)=(z,S_0/S_2,S_1/S_2,S_4/S_2).$$
--
--   The fixed complex derivations are determined on the variables by
--
--   $$\delta_0(t,x,y,u)=(1,y,6x^2-g_2/2,-x),$$
--   $$\delta_1(t,a,b,h)=(1,-6b^2+(g_2/2)a^2,
--   -1/2-g_2ab-(3g_3/2)a^2,-2g_2b^2-3g_3ab).$$
--
--   For the derivation $\delta_{j_c}$ define, for any ideal $J\subseteq A$,
--
--   $$P_r(J)=\bigl(\delta_{j_c}^k f:f\in J,\ 0\le k\le r\bigr).$$
--
--   For each chart $j$, use the same global base at every available point:
--
--   $$U_j=\{w:S_{d_j}(w)\ne0\},\qquad
--   K_j^{\mathrm{glob}}=\{r\in A:r(v_j(w))=0\text{ for every }w\in U_j\},$$
--   $$J_j^{\mathrm{glob}}=K_j^{\mathrm{glob}}+(Q_j),$$
--
--   where $d_0=0$ and $d_1=2$. Set $J_c=J_{j_c}^{\mathrm{glob}}$.
--
--   Put
--
--   $$\mathfrak q_c=\ker\bigl(A\xrightarrow{\operatorname{eval}_{v_{j_c}(z_c)}}\mathbb C\bigr).$$
--
--   For **every** $i\in\{0,1,2\}$ and every prime $\mathfrak p\subseteq\mathfrak q_c$ that is minimal over both $P_{iU}(J_c)$ and $P_{(i+1)U}(J_c)$, require
--
--   $$\operatorname{length}_{A_{\mathfrak p}}\bigl(A_{\mathfrak p}/P_{iU}(J_c)A_{\mathfrak p}\bigr)\le e_c.$$
--
--   The complete globalization theorem identifies $J_c$ with the local canonical base at $z_c$. It also proves that all possible labels $(j,i,\mathfrak p)$ satisfying the two minimal-prime conditions lie in one finite family. This family is independent of the chosen chart points. No quantitative bound on its size or total multiplicity is assumed to follow just from finiteness.
--
--   The earlier canonical-base theorem and three-step selection theorem still apply: they give height at least two, terminal containment, and a qualifying common minimal prime with starting stage in $\{0,U,2U\}$.
--
--   Their upper bounds must satisfy
--
--   $$
--   \sum_{c\in Z}e_c\le C\,m^{a(W)}n^b,
--   \qquad a(W)=\begin{cases}1&v_0=0\text{ for every }v\in V_W,\\0&\text{otherwise.}\end{cases}
--   $$
--
--   The same $C$ must work for every $X,Q,m,n,U$. Values $e_c$ outside the finite set $Z$ are irrelevant.
--
--   **Formalization Note.** This is the global-chart version of the remaining locus and degree-budget statement in [Senthil Kumar (2026), Appendix A, Theorem A.2](https://doi.org/10.1017/S001309152610145X), using the common-ideal component framework of [Philippon (1986), §5, pp. 380–382](https://www.numdam.org/item/10.24033/bsmf.2060.pdf). The complete analytic globalization theorem makes these data equivalent to the previous local canonical-base data, preserving every localized length. This theorem remains Open: locus and chart-point selection and the uniform total degree estimate are still required. Identification with the full algebraic-group ideal and gluing of the charts are not claimed by the globalization result. The constant, degree exponents and numerical sum inequality are unchanged.
-- source:
--   Philippon (1986), Lemmes de zeros dans les groupes algebriques commutatifs, Bull. Soc. Math. France 114, 355-383, section 5, pp. 380-382: global derivative ideals and finite families of components in the zero-estimate proof. https://www.numdam.org/item/10.24033/bsmf.2060.pdf. Senthil Kumar K (2026), Appendix A, Theorem A.2. https://doi.org/10.1017/S001309152610145X. The complete affine consistency theorem proves that the analytic-orbit germ kernel at any available chart point equals the ideal of relations vanishing on the entire available chart orbit. Thus the canonical base is independent of the point within each chart, and the labeled component candidates form one finite family. The old and global chart budget data are equivalent under the entire-coordinate hypothesis. Identification with the full algebraic-group ideal, gluing the two charts, locus selection and the uniform total-degree estimate remain outside this result.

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

theorem WeierstrassEllipticZeta.stabilizer_global_chart_base_degree_budget
    (L : PeriodPair) (D : EllipticSigmaDifferentialData L)
    (S : Fin 5 → ℂ → ℂ)
    (hS : ∀ j, AnalyticOnNhd ℂ (S j) Set.univ)
    (hS_value : ∀ z : ℂ, z ∉ L.lattice → ∀ j : Fin 5,
      S j z = D.sigma z ^ 3 * ![1, L.weierstrassP z, L.derivWeierstrassP z,
        weierstrassZeta L z,
        L.derivWeierstrassP z * weierstrassZeta L z + 2 * L.weierstrassP z ^ 2] j)
    (hS_ne : ∀ z : ℂ, ∃ j : Fin 5, S j z ≠ 0)
    (η : L.lattice →ₗ[ℤ] ℂ)
    (hη : ∀ ω : L.lattice, η ω = zetaQuasiPeriod L ω) :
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
        ∃ (W : Set (Fin 3 → ℂ)) (b : ℕ), W.Nonempty ∧
          (∀ w ∈ W,
            MvPolynomial.eval ![1, w 0, S 0 (w 1), S 1 (w 1), S 2 (w 1),
              S 3 (w 1) + w 2 * S 0 (w 1), S 4 (w 1) + w 2 * S 2 (w 1)] Q = 0) ∧
          b ≤ 2 ∧
          ∃ e : GraphExtensionGroup L.lattice η ⧸ linearTranslationImage L.lattice η W → ℕ,
            (∀ c ∈ X.image (fun z => (linearTranslationImage L.lattice η W).mkQ
              (extensionCurve L.lattice η z)), Nonempty (GlobalChartBaseBudget L S Q U (e c) (X + X + X))) ∧
            (∑ c ∈ X.image (fun z => (linearTranslationImage L.lattice η W).mkQ
                (extensionCurve L.lattice η z)), (e c : ℝ)) ≤
              C * (if (∀ v ∈ linearTranslationDirections W, v 0 = 0) then (m : ℝ) else 1) *
                (n : ℝ) ^ b := by sorry
