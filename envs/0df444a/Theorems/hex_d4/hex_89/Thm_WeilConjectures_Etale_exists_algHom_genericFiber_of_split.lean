-- Prove2me | Theorems.hex_d4.hex_89.Thm_WeilConjectures_Etale_exists_algHom_genericFiber_of_split
-- name    : WeilConjectures.Etale.exists_algHom_genericFiber_of_split
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:50.816157+00:00
-- url     : https://prove2.me/theorems/d489d481-26d6-5c61-9b03-cdd249c82223
-- title:
--   A cover split at level zero has a generic section
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. Let $A$ be a noetherian integrally closed strictly henselian local domain with fraction field $F$, $V\subseteq\operatorname{Spec}A$ open with complement of codimension $\ge2$, $C$ a finite finitely presented $A\langle t\rangle$-algebra étale at every prime over $V'$, $F$ an $A\langle t\rangle$-algebra killing $t$, and $r\neq0$ with $F\otimes_{A\langle t\rangle}C\cong F^r$. There is an $A\langle t\rangle$-algebra map $C\to A\langle t\rangle\otimes_AF$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Polynomial
open scoped TensorProduct
open WeilConjectures.Etale.FormalCoverTrivializations FiniteFields.Etale

theorem WeilConjectures.Etale.exists_algHom_genericFiber_of_split
    (A : Type) [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    (C : Type) [CommRing C] [Algebra (henselianOrigin A) C] [Module.Finite (henselianOrigin A) C]
    [Algebra.FinitePresentation (henselianOrigin A) C]
    (het : ∀ (Q : Ideal C) [hQ : Q.IsPrime],
      (Spec.map (CommRingCat.ofHom (algebraMap (henselianOrigin A) C))) ⟨Q, hQ⟩ ∈
        originalOpen A V → Algebra.IsEtaleAt (henselianOrigin A) Q)
    (F : Type) [Field F] [Algebra A F] [IsFractionRing A F] [Algebra (henselianOrigin A) F]
    [IsScalarTower A (henselianOrigin A) F]
    (hker : henselianPowerIdeal A (0 + 1) ≤ RingHom.ker (algebraMap (henselianOrigin A) F))
    (r : ℕ) (hr : r ≠ 0) (hsplit : Nonempty ((F ⊗[henselianOrigin A] C) ≃ₐ[F] (Fin r → F))) :
    Nonempty (C →ₐ[henselianOrigin A] henselianOrigin A ⊗[A] F) := by sorry
