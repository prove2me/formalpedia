-- Prove2me | Theorems.hex_70.hex_87.Thm_WeilConjectures_Etale_EmbedGlobal_exists_point_embedding_global
-- name    : WeilConjectures.Etale.EmbedGlobal.exists_point_embedding_global
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:09.273909+00:00
-- url     : https://prove2.me/theorems/708755c7-adfa-5982-85ed-6aa3bc828d51
-- title:
--   A constructible torsion sheaf maps to a finite pushforward injectively at a given point
-- statement:
--   Let $X$ be locally noetherian (universe $u$), $G$ a constructible torsion abelian sheaf, generated (as an epimorphic image) by finitely many small generating sections, and $x\in X$. There are a finite morphism $f:Y\to X$, a finite abelian group $M$ and $\chi:G\to f_*\underline M$ injective on the stalks at all geometric points over $x$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 74.3 (tag 09Z6): on a Noetherian scheme every constructible abelian sheaf injects into a finite product of $f_{i*}\underline{M_i}$ with $f_i$ finite and $M_i$ finite, p. 129. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_e3.Def_WeilConjectures_Etale_FiniteApproximationEmbedding

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.EmbedGlobal
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

open WeilConjectures.Etale.Embed (InjOver)
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.EmbedGlobal.exists_point_embedding_global {X : Scheme.{u}} [IsLocallyNoetherian X]
    {G : SmallEtaleAbelianSheaf X} (hG : IsConstructibleTorsion G) (S : Finset (Gen G))
    (hS : ∀ a ∈ S, IsSmallEt a.V) [Epi (genTot S)] (x : X) :
    ∃ (d : GDatum X) (χ : G ⟶ d.sheaf), Finite (ToType d.M) ∧ InjOver χ x := by sorry
