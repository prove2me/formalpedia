-- Prove2me | Theorems.hex_71.hex_58.Thm_WeilConjectures_Etale_ProLim_exists_common_stage
-- name    : WeilConjectures.Etale.ProLim.exists_common_stage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T16:58:32.635035+00:00
-- url     : https://prove2.me/theorems/7158de9c-2397-5bc2-9198-3df04afe9760
-- title:
--   In a cofiltered category, finitely many arrows into an object and an object over it factor through a common stage
-- statement:
--   Let $I$ be a cofiltered category (here the index category of a cofiltered diagram of étale schemes over $Y$), $i\in I$, finitely many arrows $a_\alpha:k_\alpha\to i$ ($\alpha$ in a finite type) and an object $l\to i$ of the slice category over $i$. There are $m\in I$, an arrow $b:m\to l$ and arrows $b'_\alpha:m\to k_\alpha$ such that $b'_\alpha\circ a_\alpha$ equals $b$ followed by $l\to i$ for every $\alpha$ (composition written left to right).
-- source:
--   Auxiliary lemma of this formalization (standard category theory, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {Y : Scheme.{u}}
  {I : Type u}
  [SmallCategory I]
  [IsCofiltered I]
  {E : I ⥤ Y.Etale}

theorem WeilConjectures.Etale.ProLim.exists_common_stage {ι : Type*} [Finite ι] {i : I} (k : ι → I) (a : ∀ α, k α ⟶ i)
    (l : Over i) :
    ∃ (m : I) (b : m ⟶ l.left) (b' : ∀ α, m ⟶ k α), ∀ α, b' α ≫ a α = b ≫ l.hom := by sorry
