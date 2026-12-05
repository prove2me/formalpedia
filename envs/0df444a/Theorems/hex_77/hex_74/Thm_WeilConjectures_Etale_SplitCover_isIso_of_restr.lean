-- Prove2me | Theorems.hex_77.hex_74.Thm_WeilConjectures_Etale_SplitCover_isIso_of_restr
-- name    : WeilConjectures.Etale.SplitCover.isIso_of_restr
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T19:14:37.240265+00:00
-- url     : https://prove2.me/theorems/77745579-40b5-58c4-bcf4-8c1b6776cd03
-- title:
--   Isomorphisms of sheaves are detected on the pieces of a split cover
-- statement:
--   For a split cover $Y=\coprod_kX$ with sections $\sigma_k$, a map of abelian sheaves on $Y$ is an isomorphism if its restrictions along all $\sigma_k$ are.
-- source:
--   Auxiliary lemma of this formalization (étale sheaves, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
open WeilConjectures.Etale
open SplitCover
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open scoped ZeroObject
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} {π : Y ⟶ X} (S : SplitCover π)
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.SplitCover.isIso_of_restr {H₁ H₂ : SmallEtaleAbelianSheaf Y} (φ : H₁ ⟶ H₂)
    (h : ∀ k, IsIso ((restr (S.σ k)).map φ)) : IsIso φ := by sorry
