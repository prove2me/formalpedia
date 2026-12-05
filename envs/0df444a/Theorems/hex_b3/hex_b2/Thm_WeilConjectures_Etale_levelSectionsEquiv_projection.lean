-- Prove2me | Theorems.hex_b3.hex_b2.Thm_WeilConjectures_Etale_levelSectionsEquiv_projection
-- name    : WeilConjectures.Etale.levelSectionsEquiv_projection
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:12:05.037755+00:00
-- url     : https://prove2.me/theorems/b3b26007-590a-5c6a-9d16-ab92652e6fea
-- title:
--   `levelSectionsEquiv` is compatible with the transition maps
-- statement:
--   Let $A$ be a ring, $U\subseteq\operatorname{Spec}A[[t]]$ open and $E$ an étale $U$-scheme. For $m\ge0$, $U_m$ (Lean `level U m`) is $U\times_{\operatorname{Spec}A[[t]]}\operatorname{Spec}A[[t]]/(t^{m+1})$, with its inclusion into $U$ and its projection to $\operatorname{Spec}A[[t]]/(t^{m+1})$; a level $m$ trivialization of rank $r$ (Lean `Trivialization U E r m`) is an isomorphism of étale $U_m$-schemes $E\times_UU_m\cong\coprod^rU_m$, `restrictTrivialization` restricts it to a lower level, and `levelSection` gives its $r$ sections $U_m\to E$. For $m\le n$ and $z\in A[[t]]/(t^{n+1})$, `levelSectionsEquiv` at level $m$ of the reduction of $z$ is the restriction to $U_m$ of `levelSectionsEquiv` at level $n$ of $z$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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

theorem WeilConjectures.Etale.levelSectionsEquiv_projection (U : (Spec (.of (PowerSeries A))).Opens) {m n : ℕ}
    (h : m ≤ n)
    (hθm : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A m))).inv ≫
      (levelQuotientProjection U m).appTop))
    (hθn : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A n))).inv ≫
      (levelQuotientProjection U n).appTop)) (z : powerQuotient A n) :
    levelSectionsEquiv U m hθm (powerProjection A h z) =
      (levelTransition U h).appTop (levelSectionsEquiv U n hθn z) := by sorry
