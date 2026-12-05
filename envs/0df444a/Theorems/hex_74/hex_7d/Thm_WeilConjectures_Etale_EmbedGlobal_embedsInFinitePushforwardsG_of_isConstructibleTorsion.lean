-- Prove2me | Theorems.hex_74.hex_7d.Thm_WeilConjectures_Etale_EmbedGlobal_embedsInFinitePushforwardsG_of_isConstructibleTorsion
-- name    : WeilConjectures.Etale.EmbedGlobal.embedsInFinitePushforwardsG_of_isConstructibleTorsion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:50:14.732099+00:00
-- url     : https://prove2.me/theorems/747db591-7586-5afe-974a-b7e485a25392
-- title:
--   Constructible torsion sheaves on a noetherian scheme embed into finite pushforwards
-- statement:
--   For a noetherian scheme $X$ (universe $u$) and a constructible torsion abelian sheaf $G$ on $X_{ét}$, `EmbedsInFinitePushforwardsG G` holds: $G$ embeds into a finite direct sum of pushforwards of finite constant sheaves along finite morphisms.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ff.hex_2c.Def_WeilConjectures_Etale_FinitePushforwardEmbedding

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.EmbedGlobal
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}}

theorem WeilConjectures.Etale.EmbedGlobal.embedsInFinitePushforwardsG_of_isConstructibleTorsion [IsNoetherian X] (G : SmallEtaleAbelianSheaf X)
    (hG : IsConstructibleTorsion G) : EmbedsInFinitePushforwardsG G := by sorry
