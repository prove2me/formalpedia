-- Prove2me | Theorems.hex_87.hex_01.Thm_WeilConjectures_Etale_subsingleton_milnor_of_normal
-- name    : WeilConjectures.Etale.subsingleton_milnor_of_normal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:06:30.034014+00:00
-- url     : https://prove2.me/theorems/870174a0-530b-4197-9584-5b07d3a4ce65
-- title:
--   Vanishing on the Milnor fibre of the affine line from the normal case
-- statement:
--   For $t:\operatorname{Spec}K\to\operatorname{Spec}A$, $f:X\to\operatorname{Spec}A$ and a geometric point $a:\operatorname{Spec}\Omega\to X$, the Milnor fibre ring (Lean `milnorRing t f a`) is the colimit of $\Gamma(N,\mathcal O)\otimes_AK$ over the étale neighbourhoods $N$ of $a$, i.e. $\mathcal O^{sh}_{X,a}\otimes_AK$; `DiesLocally t f a Λ v` says that for every étale neighbourhood $N\to X$ of $a$, every class in $H^v(N\times_AK,\Lambda)$ vanishes on $N'\times_AK$ for some étale neighbourhood $N'\to N$ of $a$. `HasFiniteTypeModel A` says that $A$ is isomorphic to the strict henselization of a scheme locally of finite type over a perfect field at a geometric point. Let $A$ be a noetherian strictly henselian local ring with a finite type model, $\ell$ invertible in $A$, $t:\operatorname{Spec}K\to\operatorname{Spec}A$ with $K$ separably closed and algebraic over the image of $A$, and $a$ a geometric point of $\mathbb A^1_A$ whose image is a closed point lying over the closed point of $\operatorname{Spec}A$. If `NormalHHyp` holds for $n=\ell^{\nu+1}$, $\Lambda$ and $v$, then $H^v$ of the Milnor fibre of $\mathbb A^1_A\to\operatorname{Spec}A$ at $a$ has at most one element.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Proposition 2.2 and its proof, pp. 59–59 (PDF pp. 64–64). P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, 2.3.3, reductions a)–e) in the proof of Proposition 2.3, pp. 60–61 (PDF pp. 65–66). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 (reductions to $A$ normal; $A\{t\}\otimes_AA'=A'\{t\}$; the $t$-adic completion of $A'\{t\}$ is $A'[[t]]$), p. 77 (PDF p. 93). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_be.hex_f7.Def_WeilConjectures_Etale_SubsingletonOriginOfNormalDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.PoincareDuality.Normalization WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.subsingleton_milnor_of_normal (ℓ : ℕ) (ν : ℕ) {A : Type} [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)] [IsNoetherianRing A]
    (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
    {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))
    (ha₁ : IsClosed ({a default} : Set (Spec (.of (Polynomial A)))))
    (ha₂ : (a ≫ piA1 A) default = IsLocalRing.closedPoint A)
    (hK : IsAlgOver (baseK t).hom) (Λ : Ab.{1}) (v : ℕ) (hN : NormalHHyp (ℓ ^ (ν + 1)) Λ v) :
    Subsingleton (SmallEtaleCohomology (Spec (milnorRing t (piA1 A) a))
      (const (Spec (milnorRing t (piA1 A) a)) Λ) v) := by sorry
