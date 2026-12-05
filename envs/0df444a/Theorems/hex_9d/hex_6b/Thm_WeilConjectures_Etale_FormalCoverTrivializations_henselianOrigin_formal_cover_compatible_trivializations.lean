-- Prove2me | Theorems.hex_9d.hex_6b.Thm_WeilConjectures_Etale_FormalCoverTrivializations_henselianOrigin_formal_cover_compatible_trivializations
-- name    : WeilConjectures.Etale.FormalCoverTrivializations.henselianOrigin_formal_cover_compatible_trivializations
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:13.336161+00:00
-- url     : https://prove2.me/theorems/9d6b620c-2b03-5144-b74b-7b7a8113a745
-- title:
--   Completion of $A\langle t\rangle$ and lifting of trivializations of finite étale covers of $V'$
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. $e_C$ is a ring isomorphism from the $t$-adic completion of $A\langle t\rangle$ to $A[[t]]$ compatible with truncations modulo $t^n$; it gives a ring map $A\langle t\rangle\to A[[t]]$ (Lean `formalCompletionMap`), and $\hat U\subseteq\operatorname{Spec}A[[t]]$ (Lean `completedOpen A V e_C`) is the preimage of $V'$. A `TruncationComparison` consists of compatible isomorphisms $A\langle t\rangle/(t^{m+1})\cong A[[t]]/(t^{m+1})$ and $\hat U_m\cong V'_m$. Let $A$ be a ring, $U\subseteq\operatorname{Spec}A[[t]]$ open and $E$ an étale $U$-scheme. For $m\ge0$, $U_m$ (Lean `level U m`) is $U\times_{\operatorname{Spec}A[[t]]}\operatorname{Spec}A[[t]]/(t^{m+1})$, with its inclusion into $U$ and its projection to $\operatorname{Spec}A[[t]]/(t^{m+1})$; a level $m$ trivialization of rank $r$ (Lean `Trivialization U E r m`) is an isomorphism of étale $U_m$-schemes $E\times_UU_m\cong\coprod^rU_m$, `restrictTrivialization` restricts it to a lower level, and `levelSection` gives its $r$ sections $U_m\to E$. Let $A$ be a noetherian integrally closed strictly henselian local domain and $V\subseteq\operatorname{Spec}A$ open with complement of codimension $\ge2$. There is $e_C$ compatible with truncations such that $A\langle t\rangle\to A[[t]]$ is injective and flat, a `TruncationComparison` exists, and for every finite étale $\pi:W\to V'$, with $E$ its base change to $\hat U$: each $E\times_{\hat U}\hat U_m$ is finite over $\hat U_m$, and every level $0$ trivialization of $E$ lifts uniquely to every level and to a unique compatible family.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 (reductions to $A$ normal; $A\{t\}\otimes_AA'=A'\{t\}$; the $t$-adic completion of $A'\{t\}$ is $A'[[t]]$), p. 77 (PDF p. 93). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.FormalCoverTrivializations
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.PuncturedSectionAlgebra

theorem WeilConjectures.Etale.FormalCoverTrivializations.henselianOrigin_formal_cover_compatible_trivializations
    (A : Type) [hA : CommRing A] [hHensel : HenselianLocalRing A]
    [hClosed : IsSepClosed (IsLocalRing.ResidueField A)]
    [hNoeth : IsNoetherianRing A] [hDomain : IsDomain A] [hNormal : IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    ∃ eCompletion : AdicCompletion (Polynomial.henselianVariableIdeal A)
        (Polynomial.henselianOrigin A) ≃+* PowerSeries A,
      (∀ n z, Polynomial.henselianPowerQuotientEquiv A n
          (Polynomial.henselianCompletionEval A n z) =
        Ideal.Quotient.mk (Polynomial.polynomialPowerIdeal A n)
          (PowerSeries.trunc n (eCompletion z))) ∧
      Function.Injective (formalCompletionMap A eCompletion) ∧
      (formalCompletionMap A eCompletion).Flat ∧
      Nonempty (TruncationComparison A V eCompletion) ∧
      (letI completionAlgebra : Algebra (Polynomial.henselianOrigin A) (PowerSeries A) :=
        (formalCompletionMap A eCompletion).toAlgebra
       ∀ {Vprime : Scheme.{0}} (π : Vprime ⟶ (originalOpen A V).toScheme)
         [hFinite : IsFinite π] [hEtale : Etale π],
         let Uhat := completedOpen A V eCompletion
         let E := completedObject (S := PowerSeries A) π
         (∀ m, IsFinite (levelObject Uhat E m).hom) ∧
         ∀ (r : ℕ) (e0 : Trivialization Uhat E r 0),
           (∀ m, ∃! e : Trivialization Uhat E r m,
             restrictTrivialization Uhat E r (Nat.zero_le m) e = e0) ∧
           ∃! e : (∀ m, Trivialization Uhat E r m),
             IsLiftFamily Uhat E r e0 e) := by sorry
