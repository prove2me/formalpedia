-- Prove2me | Theorems.hex_b1.hex_ad.Thm_WeilConjectures_PoincareDuality_FundSucc_oneStep
-- name    : WeilConjectures.PoincareDuality.FundSucc.oneStep
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:39:10.755461+00:00
-- url     : https://prove2.me/theorems/b1ada7a0-0d15-550a-9a46-62539811c081
-- title:
--   The induction step of the fundamental lemma
-- statement:
--   `FundamentalLemma ℓ d`: for $X$ proper and locally projective over an algebraically closed field with open $U$ smooth of dimension $d$, every étale $V\to U$ and closed point $v$ of $V$ have an affine étale neighbourhood $W\to V$ on which the maps induced on compactly supported cohomology $H^q_c$ of the generator sheaves $j_!\Lambda_\nu$ vanish for $q\neq2d$. If `FundamentalLemma ℓ d` holds, the relative conclusion holds for an elementary fibration of relative dimension 1 over a $d$-dimensional smooth base compactified in a proper locally projective scheme.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Fundamental Lemma 1.14, p. 145 (PDF p. 161), proof pp. 146–149 (PDF pp. 162–165). Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, proof of Lemma 1.14, induction step, p. 148 (PDF p. 164), via the Leray spectral sequence. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.FundSucc
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Curve
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem WeilConjectures.PoincareDuality.FundSucc.oneStep (d : ℕ) (hd : FundamentalLemma ℓ d) {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {Sb Zs : Scheme.{0}} (gS : Sb ⟶ Spec (.of K)) (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    [IsProper gS] (hprojS : TraceFormula.Additivity.LocallyProjective K gS)
    [SmoothOfRelativeDimension d (jCompl iS ≫ gS)]
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (hrel : ∀ (W₀ : Scheme.{0}) (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀] (w₀ : W₀),
      IsClosed ({w₀} : Set W₀) → ∀ ν, RelStepConclusion ℓ D e j₀ ν w₀)
    (ν : ℕ) {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀] (w₀ : W₀)
    (hw₀ : IsClosed ({w₀} : Set W₀)) :
    ∃ (W₁ : Scheme.{0}) (j₁ : W₁ ⟶ W₀) (_ : Etale j₁) (w₁ : W₁),
      IsAffine W₁ ∧ IsClosed ({w₁} : Set W₁) ∧ j₁ w₁ = w₀ ∧
      ∀ q p, p + q ≠ 2 * (d + 1) → hcRel D e iS eS (shriekGenMap ℓ j₀ j₁ ν) q p = 0 := by sorry
