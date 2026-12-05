-- Prove2me | Theorems.hex_d0.hex_60.Thm_WeilConjectures_Etale_henselianOrigin_sections_formal_completion
-- name    : WeilConjectures.Etale.henselianOrigin_sections_formal_completion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:57.358038+00:00
-- url     : https://prove2.me/theorems/d060cc21-ba55-5d2c-ac24-b193693d29b5
-- title:
--   Sections of a finite étale cover of $V'$ after completion
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. $e_C$ is a ring isomorphism from the $t$-adic completion of $A\langle t\rangle$ to $A[[t]]$ compatible with truncations modulo $t^n$; it gives a ring map $A\langle t\rangle\to A[[t]]$ (Lean `formalCompletionMap`), and $\hat U\subseteq\operatorname{Spec}A[[t]]$ (Lean `completedOpen A V e_C`) is the preimage of $V'$. A `TruncationComparison` consists of compatible isomorphisms $A\langle t\rangle/(t^{m+1})\cong A[[t]]/(t^{m+1})$ and $\hat U_m\cong V'_m$. `sectionRingMap f` is the ring map $R\to\Gamma(V,\mathcal O)$ of $f:V\to\operatorname{Spec}R$, and `sectionCoverMap f` the morphism $\operatorname{Spec}\Gamma(V,\mathcal O)\to\operatorname{Spec}R$. Let $A$ be a noetherian integrally closed strictly henselian local domain and $V$ open with complement of codimension $\ge2$. There is $e_C$ compatible with truncations such that $A\langle t\rangle\to A[[t]]$ is injective and flat, and for every finite étale $\pi:W\to V'$, with $\hat W=W\times_{\operatorname{Spec}A\langle t\rangle}\operatorname{Spec}A[[t]]$: there is an $A[[t]]$-algebra isomorphism $\Gamma(W,\mathcal O)\otimes_{A\langle t\rangle}A[[t]]\cong\Gamma(\hat W,\mathcal O)$, equal to `sectionTensorMap` and sending $b\otimes s$ to $b\cdot s$, and $\hat W\cong\operatorname{Spec}\Gamma(\hat W,\mathcal O)\times_{\operatorname{Spec}A[[t]]}\hat U$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Stacks Project, chapter Cohomology of Schemes (chapter PDF compiled 2026-07-14), Lemma 5.2 (tag 02KH), flat base change, p. 10. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 (reductions to $A$ normal; $A\{t\}\otimes_AA'=A'\{t\}$; the $t$-adic completion of $A'\{t\}$ is $A'[[t]]$), p. 77 (PDF p. 93). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_4f.hex_f0.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_FormalPuncturedSpectrumBaseChange

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra
open scoped TensorProduct

theorem WeilConjectures.Etale.henselianOrigin_sections_formal_completion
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
      (let R := Polynomial.henselianOrigin A
       let S := PowerSeries A
       letI completionAlgebra : Algebra R S := (formalCompletionMap A eCompletion).toAlgebra
       let q : Spec (.of R) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A R))
       let U := q ⁻¹ᵁ V
       ∀ {Vprime : Scheme.{0}} (π : Vprime ⟶ U.toScheme)
         [finiteCover : IsFinite π] [etaleCover : Etale π],
         let f := π ≫ U.ι
         let g := formalBaseMorphism (R := R) (S := S)
         let Vhat := completedCover (S := S) π
         let fhat := pullback.snd f g
         letI sectionAlgebra : Algebra R Γ(Vprime, ⊤) := (sectionRingMap f).toAlgebra
         letI tensorCompletedAlgebra : Algebra S (Γ(Vprime, ⊤) ⊗[R] S) :=
           Algebra.TensorProduct.rightAlgebra
         letI completedSectionAlgebra : Algebra S Γ(Vhat, ⊤) := (sectionRingMap fhat).toAlgebra
         ∃ e : (Γ(Vprime, ⊤) ⊗[R] S) ≃ₐ[S] Γ(Vhat, ⊤),
           e.toRingHom = sectionTensorMap (S := S) f ∧
           (∀ b s, e (b ⊗ₜ[R] s) = (pullback.fst f g).appTop b * sectionRingMap fhat s) ∧
           IsPullback Vhat.toSpecΓ (completedCoverToOpen (S := S) π)
             (sectionCoverMap fhat) (completedPuncturedOpen (S := S) U).ι) := by sorry
