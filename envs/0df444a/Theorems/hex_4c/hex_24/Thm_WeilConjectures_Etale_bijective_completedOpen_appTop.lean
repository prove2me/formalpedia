-- Prove2me | Theorems.hex_4c.hex_24.Thm_WeilConjectures_Etale_bijective_completedOpen_appTop
-- name    : WeilConjectures.Etale.bijective_completedOpen_appTop
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T17:59:47.311203+00:00
-- url     : https://prove2.me/theorems/4c247cd4-4c4c-5871-a152-0ac35733d907
-- title:
--   Hartogs on $\hat U$: $\Gamma(\operatorname{Spec}A[[t]])\to\Gamma(\hat U)$ is bijective
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. $e_C$ is a ring isomorphism from the $t$-adic completion of $A\langle t\rangle$ to $A[[t]]$ compatible with truncations modulo $t^n$; it gives a ring map $A\langle t\rangle\to A[[t]]$ (Lean `formalCompletionMap`), and $\hat U\subseteq\operatorname{Spec}A[[t]]$ (Lean `completedOpen A V e_C`) is the preimage of $V'$. A `TruncationComparison` consists of compatible isomorphisms $A\langle t\rangle/(t^{m+1})\cong A[[t]]/(t^{m+1})$ and $\hat U_m\cong V'_m$. Let $A$ be a noetherian integrally closed henselian local domain and $V$ open with complement of codimension $\ge2$. The restriction $\Gamma(\operatorname{Spec}A[[t]],\mathcal O)\to\Gamma(\hat U,\mathcal O)$ is bijective.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Stacks Project, chapter Properties of Schemes (chapter PDF compiled 2026-07-14), Lemma 12.5 (tag 0345), p. 16. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 157.4 (tag 031S), Serre's criterion, p. 429. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

theorem WeilConjectures.Etale.bijective_completedOpen_appTop (A : Type) [CommRing A] [HenselianLocalRing A]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    (eC : AdicCompletion (Polynomial.henselianVariableIdeal A) (Polynomial.henselianOrigin A)
      ≃+* PowerSeries A)
    (hT : ∀ n z, Polynomial.henselianPowerQuotientEquiv A n
        (Polynomial.henselianCompletionEval A n z) =
      Ideal.Quotient.mk (Polynomial.polynomialPowerIdeal A n) (PowerSeries.trunc n (eC z))) :
    Function.Bijective (completedOpen A V eC).ι.appTop := by sorry
