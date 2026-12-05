-- Prove2me | Theorems.hex_9c.hex_d2.Thm_WeilConjectures_Etale_EmbedGlobal_exists_epi_genTot_small
-- name    : WeilConjectures.Etale.EmbedGlobal.exists_epi_genTot_small
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:06.259638+00:00
-- url     : https://prove2.me/theorems/9cd2e26a-b2b3-5107-b82e-707161c7a315
-- title:
--   A constructible torsion sheaf on a noetherian scheme is a quotient of finitely many small generators
-- statement:
--   For a noetherian scheme $X$ (universe $u$) and a constructible torsion abelian sheaf $G$ on $X_{ét}$, there is a finite set $S$ of generating sections $(V_a,N_a,t_a)$, each $V_a$ affine and mapping into an affine open of $X$, such that the induced morphism $\bigoplus_{a\in S}j_{a!}\mathbb Z/N_a\to G$ is an epimorphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.2 (tag 03SA): on a quasi-compact quasi-separated scheme a torsion abelian sheaf is a filtered colimit of constructible abelian sheaves, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_e3.Def_WeilConjectures_Etale_FiniteApproximationEmbedding

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.EmbedGlobal
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim
open scoped ZeroObject
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}}

theorem WeilConjectures.Etale.EmbedGlobal.exists_epi_genTot_small [IsNoetherian X] {G : SmallEtaleAbelianSheaf X}
    (hG : IsConstructibleTorsion G) :
    ∃ S : Finset (Gen G), (∀ a ∈ S, IsSmallEt a.V) ∧ Epi (genTot S) := by sorry
