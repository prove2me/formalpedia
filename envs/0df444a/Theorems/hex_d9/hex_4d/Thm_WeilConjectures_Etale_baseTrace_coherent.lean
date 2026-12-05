-- Prove2me | Theorems.hex_d9.hex_4d.Thm_WeilConjectures_Etale_baseTrace_coherent
-- name    : WeilConjectures.Etale.baseTrace_coherent
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:09.64277+00:00
-- url     : https://prove2.me/theorems/d94d2d3d-828a-5363-a87c-c011809e5920
-- title:
--   Coherence of base traces over two members of the covering class
-- statement:
--   Let $\mathcal B$ be a class of open immersions into $U$ stable under open precomposition and $T_\iota:H(\iota_!(\mathbb Z/N))\to A$ base maps compatible with the faces. For $f:Q\to\iota_1$ and $g:Q\to\iota_2$ in $U_{\text{ét}}$ with $\iota_1,\iota_2\in\mathcal B$, $H(\texttt{genArrow }f)\circ T_{\iota_1}=H(\texttt{genArrow }g)\circ T_{\iota_2}$.
--   For an étale $Q\to X$, $G(Q)=Q_!(\mathbb Z/N)$ (`genSheaf Q N`) has the canonical section `eSec Q N`; for $f:Q\to R$ over $X$, `genArrow f N` $:G(Q)\to G(R)$ is the map sending the canonical section of $Q$ to the restriction of that of $R$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 c), pp. 359–360; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter II, 1.11, pp. 142–143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_7f.Def_WeilConjectures_Etale_GenArrow
import Definitions.hex_ee.hex_2f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionSection

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
open WeilConjectures.PoincareDuality.TraceFK
variable {U : Scheme.{0}} {𝒞 : Type*} [Category 𝒞] (H : SmallEtaleAbelianSheaf U ⥤ 𝒞) (N : ℕ) {A : 𝒞}
  (B : ∀ ⦃W : Scheme.{0}⦄, (W ⟶ U) → Prop)
  (T : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι], B ι →
    (H.obj (genSheaf (Scheme.Etale.mk ι) N) ⟶ A))

theorem WeilConjectures.Etale.baseTrace_coherent
    (hBs : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) (b : W' ⟶ W) [IsOpenImmersion ι] [IsOpenImmersion b],
      B ι → B (b ≫ ι))
    (hT : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : B ι) (b : W' ⟶ W) [IsOpenImmersion b],
      H.map (genArrow (genTransitionSiteArrow ι b) N) ≫ T ι hι = T (b ≫ ι) (hBs ι b hι))
    (Q : U.Etale) {W₁ W₂ : Scheme.{0}} (ι₁ : W₁ ⟶ U) [IsOpenImmersion ι₁] (h₁ : B ι₁)
    (ι₂ : W₂ ⟶ U) [IsOpenImmersion ι₂] (h₂ : B ι₂)
    (f : Q ⟶ Scheme.Etale.mk ι₁) (g : Q ⟶ Scheme.Etale.mk ι₂) :
    H.map (genArrow f N) ≫ T ι₁ h₁ = H.map (genArrow g N) ≫ T ι₂ h₂ := by sorry
