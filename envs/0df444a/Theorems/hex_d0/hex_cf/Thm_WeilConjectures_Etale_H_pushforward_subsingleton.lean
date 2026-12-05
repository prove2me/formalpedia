-- Prove2me | Theorems.hex_d0.hex_cf.Thm_WeilConjectures_Etale_H_pushforward_subsingleton
-- name    : WeilConjectures.Etale.H_pushforward_subsingleton
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:56:48.075609+00:00
-- url     : https://prove2.me/theorems/d0cf6a07-b5bd-5ed8-a790-3d34ebae24c8
-- title:
--   Higher cohomology of a pushforward of a relatively acyclic sheaf vanishes
-- statement:
--   Let $f:Y\to X$ (universe $u$), $\mathfrak B$ a set of étale $X$-schemes generating a covering sieve of every étale $X$-scheme, and $G$ an abelian sheaf on $Y_{ét}$ that is relatively acyclic for $\mathfrak B$ (`RelAcyclic f 𝔅 G`: $H^{q+1}(Y,G)=0$ and $\operatorname{Ext}^{q+1}(\mathbb Z[V\times_XY],G)=0$ for $V\in\mathfrak B$, all $q$). Then $H^{q+1}(X_{ét},f_*G)=0$ for all $q$.
-- source:
--   Leray-type vanishing; auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0d.hex_93.Def_WeilConjectures_Etale_RelativeAcyclicityComplement

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X)
variable {f}
attribute [local instance] Ext.subsingleton_of_injective

theorem WeilConjectures.Etale.H_pushforward_subsingleton {𝔅 : Set X.Etale}
    (h𝔅 : ∀ U : X.Etale, Sieve.generate (fun V (_ : V ⟶ U) ↦ V ∈ 𝔅) ∈ smallEtaleSiteTopology X U)
    {G : SmallEtaleAbelianSheaf Y} (hG : RelAcyclic f 𝔅 G) (q : ℕ) :
    Subsingleton (((smallEtalePushforward f).obj G).H (q + 1)) := by sorry
