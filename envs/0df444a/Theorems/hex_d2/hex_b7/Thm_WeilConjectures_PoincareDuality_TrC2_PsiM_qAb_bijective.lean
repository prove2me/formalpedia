-- Prove2me | Theorems.hex_d2.hex_b7.Thm_WeilConjectures_PoincareDuality_TrC2_PsiM_qAb_bijective
-- name    : WeilConjectures.PoincareDuality.TrC2.PsiM_qAb_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:44.599861+00:00
-- url     : https://prove2.me/theorems/d2b73d2b-c088-5ac3-bcf5-7509c5a0cdb0
-- title:
--   The trace of a finite étale cover is bijective on $H^2_c(-,\mathbb Q_\ell/\mathbb Z_\ell)$
-- statement:
--   With $\bar C$, $C$ and $\mathrm{Tr}$ as in the curve duality setting and $f:\bar C''\to\bar C$ finite from a smooth proper integral curve, surjective and finite étale over $C$, the map $\Psi_{\mathbb Q_\ell/\mathbb Z_\ell}$ induced on $H^2_c$ by the trace is bijective.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, 1.1; SGA 4, tome 3, Exp. XVIII, 1.1.3. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_24.hex_57.Def_WeilConjectures_PoincareDuality_CurveDualityTraceHeavy3
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TrC2
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FinPush WeilConjectures.PoincareDuality.ExtQ
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]
include c

theorem WeilConjectures.PoincareDuality.TrC2.PsiM_qAb_bijective (hℓ : (ℓ : K) ≠ 0)
    (Tr : SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ)
    {X'' : Scheme.{0}} [IsIntegral X''] (c'' : X'' ⟶ Spec (.of K)) [IsProper c'']
    [SmoothOfRelativeDimension 1 c''] (f : X'' ⟶ Cb) [IsFinite f] (hfc : f ≫ c = c'')
    [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]
    [Surjective (pullback.fst (jCompl i) f)] :
    Function.Bijective (PsiM i f (qAb ℓ) 2) := by sorry
