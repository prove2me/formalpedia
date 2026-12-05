-- Prove2me | Theorems.hex_c5.hex_88.Thm_WeilConjectures_Etale_shriekCartesianIso_paste
-- name    : WeilConjectures.Etale.shriekCartesianIso_paste
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:21.099549+00:00
-- url     : https://prove2.me/theorems/c58842ce-7385-5f0b-b33a-4f42d639366e
-- title:
--   The base change isomorphism for $j_!$ composes along pasted squares
-- statement:
--   Let $j:U\to X$ be étale and two cartesian squares $P_2=U\times_XY$ (along $f_2$, with étale $j_2:P_2\to Y$) and $P_1=P_2\times_YY_1$ (along $f_1$, with étale $j_1$). The isomorphism $(f_2f_1)^*j_!\cong j_{1!}(p_2p_1)^*$ of the pasted square is the composite of the isomorphisms of the two squares, up to the canonical isomorphisms $(f_2f_1)^*\cong f_1^*f_2^*$ and $(p_2p_1)^*\cong p_1^*p_2^*$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Lemma 8.2 (3): compatibility of $f_!$ with base change, p. 82 (PDF p. 98). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

theorem WeilConjectures.Etale.shriekCartesianIso_paste {U X Y P₂ Y₁ P₁ : Scheme.{0}}
    (j : U ⟶ X) [Etale j] {f₂ : Y ⟶ X} {p₂ : P₂ ⟶ U} {j₂ : P₂ ⟶ Y} [Etale j₂]
    (H₂ : IsPullback p₂ j₂ j f₂) {f₁ : Y₁ ⟶ Y} {p₁ : P₁ ⟶ P₂} {j₁ : P₁ ⟶ Y₁} [Etale j₁]
    (H₁ : IsPullback p₁ j₁ j₂ f₁) (F : SmallEtaleAbelianSheaf U) :
    (shriekCartesianIso j (f₁ ≫ f₂) (p₁ ≫ p₂) j₁ (H₁.paste_horiz H₂)).hom.app F =
      (smallEtalePullbackComp f₁ f₂).hom.app ((shriek j).obj F) ≫
        (smallEtalePullback f₁).map ((shriekCartesianIso j f₂ p₂ j₂ H₂).hom.app F) ≫
        (shriekCartesianIso j₂ f₁ p₁ j₁ H₁).hom.app ((smallEtalePullback p₂).obj F) ≫
        (shriek j₁).map ((smallEtalePullbackComp p₁ p₂).inv.app F) := by sorry
