-- Prove2me | Theorems.hex_a1.hex_43.Thm_OAI_NumberTheory_Vojta_Unbounded_relative_truncated_height_inequality
-- name    : OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T22:13:27.780492+00:00
-- url     : https://prove2.me/theorems/a143a30e-eafc-5001-ba04-4589e39ded4b
-- title:
--   §1.2 — truncated Vojta inequality with a varying base field and relative ramification term
-- statement:
--   OpenAI, p. 3: “Under a finite extension $E/F$, a contact at $w$ persists at every $u \mid w$. With denominator $[E:\mathbb Q]$, the local degree formula writes the old numerator as $\sum_{u \mid w} e_{u/w} \log \#\kappa(u)$, where $e_{u/w}$ is the ramification index. The new numerator counts each $u$ once. The difference gives the loss [ABC, Lemma 14.1]: $\frac{1}{[E:\mathbb Q]} \sum_{u \mid w} (e_{u/w} - 1) \log \#\kappa(u)$.”
--
--   **Formalization note.** The paper contains no numbered statement of the inequality below; this paragraph, on the passage from a field $F$ to an extension $E$ in the proof of Corollary 1.1, is the nearest text, and the Lean statement is OpenAI's (the family description in openai/math lists it as a relative truncated Vojta inequality with a varying base field and relative ramification term).
--
--   The statement says: for every number field $K$, smooth proper integral $X$ over $K$, ideal sheaf $D$ with étale-local normal crossings, big line bundle $L$, counting model $M$, integer $b \ge 1$ and real $\eta > 0$, there is a closed proper subset $Z$ of $X$ containing the support of $D$ such that for all Weil heights $h_{KD}$ and $h_L$ of the log canonical bundle and of $L$ and every real $u > 0$ there is a real $C$ with the following property. For every number field $F$ and every number field $E$, with algebra structures over $K$ (no compatibility between them is required), every $E$-point $P$ of $X$ over $K$ with closed point outside $Z$ whose point field over $F$ (`pointField`) has degree at most $b$ over $F$, and every embedding $\sigma$ of $E$ into the algebraic closure of $K$ over $K$ and every algebraic point $x$ of $X$ equal to $P$ composed with the map of spectra of $\sigma$: $h_{KD}(x) \le \mathrm{count}_M(D, P) + \mathrm{charge}(F, E) + \eta\, h_L(x) + C \cdot \mathrm{cost}_u(F)$. Here `charge F E` is the relative ramification term and `cost u F` is $[F:\mathbb Q]^u(1 + d(F))$.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri–Lang, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf, p. 3, §1.2; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/UnboundedVojta.lean (result family 383), Apache License 2.0

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Definitions.hex_fd.hex_64.Def_VojtaUnbounded

namespace OAI.NumberTheory.Vojta.Unbounded

open NumberField IsDedekindDomain
open AlgebraicGeometry CategoryTheory

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance high] EuclideanDomain.toNontrivial ValuationRing.isLocalRing

theorem relative_truncated_height_inequality :
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (L : X.Modules) (_ : IsLine L) (_ : Big π L)
    (M : CountingModel π) (b : ℕ) (_ : 1 ≤ b) (η : ℝ) (_ : 0 < η),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (hKD hL : AlgPt π → ℝ), Weil (logCanonicalBundle π D) hKD → Weil L hL →
        ∀ u : ℝ, 0 < u →
          ∃ C : ℝ, ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
            [Algebra F E] [Algebra K E]
            (P : Pt π E) (σ : E →ₐ[K] AlgebraicClosure K)
            (x : AlgPt π) (_ : x.val = spMap σ.toRingHom ≫ P.val),
            supp P.val ∉ Z → Module.finrank F (pointField F P.val) ≤ b →
            hKD x ≤ count M D.support P + charge F E + η * hL x + C * cost u F := by
  sorry

end OAI.NumberTheory.Vojta.Unbounded
