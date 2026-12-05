-- Prove2me | Theorems.hex_95.hex_1f.Thm_WeilConjectures_Etale_exists_splitCover_nbhd
-- name    : WeilConjectures.Etale.exists_splitCover_nbhd
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:32.671936+00:00
-- url     : https://prove2.me/theorems/951fb506-8406-5d9c-8421-d977722a3b12
-- title:
--   A finite étale morphism splits over an étale neighbourhood of every point
-- statement:
--   Let $\pi:Y\to X$ be finite étale (universe $u$) and $x\in X$. There is an étale $g:V\to X$ with $x$ in its image such that the base change $Y\times_XV\to V$ is split, i.e. a finite disjoint union of copies of $V$ (`SplitCover`).
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 3200000`.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 18.3 (tag 04HN): a finite étale morphism splits into a disjoint union of isomorphisms over an étale neighbourhood, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem WeilConjectures.Etale.exists_splitCover_nbhd (π : Y ⟶ X) [Etale π] [IsFinite π] (x : X) :
    ∃ (V : Scheme.{u}) (g : V ⟶ X) (_ : Etale g), x ∈ Set.range g ∧
      Nonempty (SplitCover (pullback.snd π g)) := by sorry
