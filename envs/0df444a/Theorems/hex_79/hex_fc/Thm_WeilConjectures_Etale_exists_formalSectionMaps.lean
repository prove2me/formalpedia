-- Prove2me | Theorems.hex_79.hex_fc.Thm_WeilConjectures_Etale_exists_formalSectionMaps
-- name    : WeilConjectures.Etale.exists_formalSectionMaps
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:12:01.862213+00:00
-- url     : https://prove2.me/theorems/79fc2c7a-6340-5d68-ab4b-02ba2c3761a3
-- title:
--   Compatible trivializations give ring maps $\Gamma(E)\to A[[t]]$
-- statement:
--   Let $A$ be a ring, $U\subseteq\operatorname{Spec}A[[t]]$ open and $E$ an étale $U$-scheme. For $m\ge0$, $U_m$ (Lean `level U m`) is $U\times_{\operatorname{Spec}A[[t]]}\operatorname{Spec}A[[t]]/(t^{m+1})$, with its inclusion into $U$ and its projection to $\operatorname{Spec}A[[t]]/(t^{m+1})$; a level $m$ trivialization of rank $r$ (Lean `Trivialization U E r m`) is an isomorphism of étale $U_m$-schemes $E\times_UU_m\cong\coprod^rU_m$, `restrictTrivialization` restricts it to a lower level, and `levelSection` gives its $r$ sections $U_m\to E$. Let $(e_m)$ be a compatible family of rank $r$ trivializations and assume $A[[t]]/(t^{m+1})\to\Gamma(U_m,\mathcal O)$ is bijective for every $m$. There are ring maps $\psi_1,\dots,\psi_r:\Gamma(E,\mathcal O)\to A[[t]]$ fixing (the image of) $A[[t]]$ whose reductions modulo $t^{m+1}$ are given, through `levelSectionsEquiv`, by the sections of $e_m$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_3a.Def_WeilConjectures_Etale_ExistsFormalSectionMapsDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra
variable {A : Type} [CommRing A]

theorem WeilConjectures.Etale.exists_formalSectionMaps (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    (r : ℕ) (e : ∀ m, Trivialization U E r m)
    (he : ∀ (m n : ℕ) (h : m ≤ n), restrictTrivialization U E r h (e n) = e m)
    (hθ : ∀ m, Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A m))).inv ≫
      (levelQuotientProjection U m).appTop)) :
    ∃ ψ : Fin r → (Γ(E.left, ⊤) →+* PowerSeries A),
      (∀ i s, ψ i (sectionRingMap (E.hom ≫ U.ι) s) = s) ∧
      ∀ m i b, levelSectionsEquiv U m (hθ m) (Ideal.Quotient.mk (powerIdeal A m) (ψ i b)) =
        (levelSection U E r m (e m) i).appTop b := by sorry
