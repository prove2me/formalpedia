-- Prove2me | Theorems.hex_58.hex_49.Thm_WeilConjectures_Etale_FormalCoverTrivializations_formal_power_trivialization_unique_lifts
-- name    : WeilConjectures.Etale.FormalCoverTrivializations.formal_power_trivialization_unique_lifts
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:42:20.551722+00:00
-- url     : https://prove2.me/theorems/584934a4-68b6-58d4-b373-9666be6167eb
-- title:
--   Trivializations at level zero lift uniquely to all levels
-- statement:
--   Let $A$ be a ring, $U\subseteq\operatorname{Spec}A[[t]]$ open and $E$ an étale $U$-scheme. For $m\ge0$, $U_m$ (Lean `level U m`) is $U\times_{\operatorname{Spec}A[[t]]}\operatorname{Spec}A[[t]]/(t^{m+1})$, with its inclusion into $U$ and its projection to $\operatorname{Spec}A[[t]]/(t^{m+1})$; a level $m$ trivialization of rank $r$ (Lean `Trivialization U E r m`) is an isomorphism of étale $U_m$-schemes $E\times_UU_m\cong\coprod^rU_m$, `restrictTrivialization` restricts it to a lower level, and `levelSection` gives its $r$ sections $U_m\to E$. Assume $E$ is finite over $U$ and let $e_0$ be a level $0$ trivialization of rank $r$. For every $m$ there is a unique level $m$ trivialization restricting to $e_0$, and there is a unique compatible family of trivializations (Lean `IsLiftFamily`) starting at $e_0$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 45.2 (tag 04DZ), p. 65. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.FormalCoverTrivializations
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.Etale.FormalCoverTrivializations.formal_power_trivialization_unique_lifts
    (A : Type u) [hA : CommRing A]
    (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    [hFinite : IsFinite E.hom] (r : ℕ) (e0 : Trivialization U E r 0) :
    (∀ m, ∃! e : Trivialization U E r m,
      restrictTrivialization U E r (Nat.zero_le m) e = e0) ∧
    ∃! e : (∀ m, Trivialization U E r m), IsLiftFamily U E r e0 e := by sorry
