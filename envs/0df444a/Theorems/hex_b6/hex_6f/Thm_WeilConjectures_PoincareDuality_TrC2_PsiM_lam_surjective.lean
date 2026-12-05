-- Prove2me | Theorems.hex_b6.hex_6f.Thm_WeilConjectures_PoincareDuality_TrC2_PsiM_lam_surjective
-- name    : WeilConjectures.PoincareDuality.TrC2.PsiM_lam_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:11:00.295968+00:00
-- url     : https://prove2.me/theorems/b66f984a-dec7-5251-839a-f4d3a92a0a40
-- title:
--   The cohomology map of the trace of a finite étale cover is surjective in degree two
-- statement:
--   Let $f:X''\to\bar C$ be finite, with $f^{-1}(C)\to C$ finite étale and surjective over the open curve $C$, and $\ell$ invertible in $K$. The map $\Psi_\nu$ induced on $H^2_c$ by the trace $\rho_*\rho^*\Lambda_\nu\to\Lambda_\nu$ is surjective: the trace is an epimorphism and $H^3_c$ of its kernel vanishes.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Duality inputs transported along a finite étale cover”; no specific literature source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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

theorem WeilConjectures.PoincareDuality.TrC2.PsiM_lam_surjective (hℓ : (ℓ : K) ≠ 0) {X'' : Scheme.{0}} (f : X'' ⟶ Cb) [IsFinite f]
    [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]
    [Surjective (pullback.fst (jCompl i) f)] (ν : ℕ) :
    Function.Surjective (PsiM i f (Lam.{0} ℓ ν) 2) := by sorry
