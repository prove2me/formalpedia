-- Prove2me | Theorems.hex_76.hex_35.Thm_WeilConjectures_Etale_CurveCd_subsingleton_H_shriek_of_closed_prime
-- name    : WeilConjectures.Etale.CurveCd.subsingleton_H_shriek_of_closed_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:14.449773+00:00
-- url     : https://prove2.me/theorems/7635e55c-35fc-54c4-9044-9fc30cf047a9
-- title:
--   Vanishing for an extension by zero supported in a closed subscheme
-- statement:
--   Let $j:U\hookrightarrow P$ be an open immersion and $\iota:Z\to P$ a closed immersion with $j(U)\subseteq\iota(Z)$ (schemes in universe $0$). Let $\ell\in\mathbb N$, $F$ an abelian sheaf on $U_{ét}$ killed by $\ell$ with $j_!F$ constructible torsion, and $r\in\mathbb N$. If $H^r(Z_{ét},G)=0$ for every constructible torsion sheaf $G$ on $Z$ killed by $\ell$, then $H^r(P_{ét},j_!F)=0$.
-- source:
--   Cohomology of a sheaf supported on a closed subscheme is computed on that subscheme; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]
variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]

theorem WeilConjectures.Etale.CurveCd.subsingleton_H_shriek_of_closed_prime {Z : Scheme.{0}} (ι : Z ⟶ P) [IsClosedImmersion ι]
    (hsub : Set.range j.base ⊆ Set.range ι.base) (ℓ : ℕ) (F : SmallEtaleAbelianSheaf U)
    (hF : IsConstructibleTorsion ((shriek j).obj F)) (hℓF : ℓ • 𝟙 F = 0) (r : ℕ)
    (hZ : ∀ G : SmallEtaleAbelianSheaf Z, IsConstructibleTorsion G → ℓ • 𝟙 G = 0 →
      Subsingleton (G.H r)) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by sorry
