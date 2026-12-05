-- Prove2me | Theorems.hex_59.hex_94.Thm_WeilConjectures_PoincareDuality_exists_kill_hc
-- name    : WeilConjectures.PoincareDuality.exists_kill_hc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:39.465865+00:00
-- url     : https://prove2.me/theorems/59949850-5a59-5563-8986-92607e79c1f9
-- title:
--   The fundamental lemma for curves in degrees 0 and 1
-- statement:
--   For $U$ a smooth curve and $j:V\to U$ étale with a point $v$, there is an affine étale neighbourhood $W\to V$ of $v$ on which the maps induced on $H^q_c$ of the generator sheaves vanish for $q<2$.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Fundamental Lemma 1.14, p. 145 (PDF p. 161), proof pp. 146–149 (PDF pp. 162–165). Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, proof of Lemma 1.14 for curves, p. 146 (PDF p. 162): an étale neighbourhood of a point of a curve and smooth compactifications with a finite flat map between them. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]
include g

theorem WeilConjectures.PoincareDuality.exists_kill_hc [SmoothOfRelativeDimension 1 (jCompl i ≫ g)] (hℓ : (ℓ : K) ≠ 0)
    {V : Scheme.{0}} (j : V ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale j] (ν : ℕ) (v : V) :
    ∃ (W : Scheme.{0}) (h : W ⟶ V) (_ : AlgebraicGeometry.Etale h), IsAffine W ∧
      v ∈ Set.range h ∧ ∀ q < 2, hcMap i (shriekGenMap ℓ j h ν) q = 0 := by sorry
