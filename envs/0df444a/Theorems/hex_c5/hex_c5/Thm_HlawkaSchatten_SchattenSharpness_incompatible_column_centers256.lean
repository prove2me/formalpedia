-- Prove2me | Theorems.hex_c5.hex_c5.Thm_HlawkaSchatten_SchattenSharpness_incompatible_column_centers256
-- name    : HlawkaSchatten.SchattenSharpness.incompatible_column_centers256
-- status  : Open
-- author  : @DavidDenisov
-- created : 2026-12-17T23:20:31.856632+00:00
-- url     : https://prove2.me/theorems/c5c54ce2-ff9d-5173-accb-d7b9b509f38a
-- title:
--   A common center for nearly additive dual triples with incompatible column bases
-- statement:
--   Fix a finite-dimensional real inner-product space $H$ and a real exponent $p\ge256$. Write $N$ for the Schatten $p$-norm and $K=K_p$ for the cyclic constant. For an orthonormal basis $e$ write
--   $$
--    M_e(X)=\left(\sum_i\|X e_i\|_2^p\right)^{1/p}.
--   $$
--   Let $f,g,h$ be real linear forms on all endomorphisms of $H$. Each is bounded above by $M_e$ on all endomorphisms for some basis that may depend on the form. Suppose no one basis gives this bound for all three.
--
--   Assume also the following near-additivity. Whenever $a,b,c$ are nonnegative and, for every symmetric endomorphism $X$,
--   $$
--    (f+g)(X)\le(2-a)N(X),\qquad
--    (f+h)(X)\le(2-b)N(X),\qquad
--    (g+h)(X)\le(2-c)N(X),
--   $$
--   we have
--   $$
--    (K-1)(a+b+c)<2.
--   $$
--   Equivalently, subtract each dual pair norm on the symmetric subspace from $2$. The sum of these three deficits is less than $2/(K-1)$.
--
--   Prove there is a single real linear form $u$ on the endomorphisms such that for all symmetric $X$,
--   $$
--    u(X)\le N(X),\qquad
--    K\,v(X)-u(X)\le(2K-1)N(X)
--    \quad\text{for }v\in\{f+g,f+h,g+h\}.
--   $$
--   All these bounds are two-sided by testing the negative of $X$ as well.
-- source:
--   Matrix Hlawka mission https://prove2.me/missions/49b70bc2-47db-4a02-9c0e-09cb693faab8 • Real symmetric reduction https://prove2.me/theorems/f23e26b6-a96a-4703-a78f-9238713ef33a. New formulation by Codex, drawing on Ezzeri Esa’s Schatten and cyclic definitions and the Prove2Me diagonal campaign.

import Definitions.hex_75.hex_e3.Def_HlawkaSchatten_SchattenNorm
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.SchattenSharpness.incompatible_column_centers256
    (p : ℝ) (hp : 256 ≤ p) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (f g h : (H →ₗ[ℝ] H) →ₗ[ℝ] ℝ)
    (hf : ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H,
      ∀ X, f X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1/p))
    (hg : ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H,
      ∀ X, g X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1/p))
    (hh : ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H,
      ∀ X, h X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1/p))
    (incompatible : ¬ ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H,
      ∀ X, f X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1/p) ∧
           g X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1/p) ∧
           h X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1/p))
    (near : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric → f X + g X ≤ (2-a)*schattenPNorm p X) →
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric → f X + h X ≤ (2-b)*schattenPNorm p X) →
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric → g X + h X ≤ (2-c)*schattenPNorm p X) →
      (cyclicConstant p - 1) * (a+b+c) < 2) :
    ∃ u : (H →ₗ[ℝ] H) →ₗ[ℝ] ℝ,
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric → u X ≤ schattenPNorm p X) ∧
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric →
        cyclicConstant p*(f X+g X)-u X ≤ (2*cyclicConstant p-1)*schattenPNorm p X) ∧
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric →
        cyclicConstant p*(f X+h X)-u X ≤ (2*cyclicConstant p-1)*schattenPNorm p X) ∧
      (∀ X : H →ₗ[ℝ] H, X.IsSymmetric →
        cyclicConstant p*(g X+h X)-u X ≤ (2*cyclicConstant p-1)*schattenPNorm p X) := by sorry
