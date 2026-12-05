-- Prove2me | Theorems.hex_ca.hex_0a.Thm_WeilConjectures_Etale_Embed_exists_finset_locallyConstant
-- name    : WeilConjectures.Etale.Embed.exists_finset_locallyConstant
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:33:08.116454+00:00
-- url     : https://prove2.me/theorems/ca0a426c-8420-5648-b850-e81c43c0d0b9
-- title:
--   A locally constant function on the spectrum of a base change descends to a finitely generated integral subalgebra
-- statement:
--   Let $A\to C$ be smooth and $A\to K$ a map of commutative rings, and $F$ a locally constant function on $\operatorname{Spec}(C\otimes_AK)$ with values in an abelian group $M$. There is a finite set $S\subseteq K$ of elements integral over $A$ such that for every $A$-subalgebra $B\subseteq K$ containing $S$, $F$ is the pullback of a locally constant function on $\operatorname{Spec}(C\otimes_AB)$ along $\operatorname{Spec}(C\otimes_AK)\to\operatorname{Spec}(C\otimes_AB)$.
-- source:
--   Auxiliary lemma of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1b.hex_8d.Def_WeilConjectures_Etale_IdempotentsSmoothBaseChange

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Embed
open TensorProduct
variable {A C K : Type*} [CommRing A] [CommRing C] [CommRing K] [Algebra A C] [Algebra A K]
variable [Algebra.Smooth A C]

theorem WeilConjectures.Etale.Embed.exists_finset_locallyConstant {M : Type*} [AddCommGroup M]
    (F : LocallyConstant (PrimeSpectrum (C ⊗[A] K)) M) :
    ∃ S : Finset K, (∀ s ∈ S, IsIntegral A s) ∧ ∀ B : Subalgebra A K, (↑S : Set K) ⊆ B →
      ∃ F' : LocallyConstant (PrimeSpectrum (C ⊗[A] B)) M,
        F'.comap ⟨PrimeSpectrum.comap (mapSub A C K B).toRingHom,
          PrimeSpectrum.continuous_comap _⟩ = F := by sorry
