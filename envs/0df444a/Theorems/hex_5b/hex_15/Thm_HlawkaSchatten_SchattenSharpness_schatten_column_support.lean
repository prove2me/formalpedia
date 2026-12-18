-- Prove2me | Theorems.hex_5b.hex_15.Thm_HlawkaSchatten_SchattenSharpness_schatten_column_support
-- name    : HlawkaSchatten.SchattenSharpness.schatten_column_support
-- status  : Proved
-- author  : @DavidDenisov
-- created : 2026-12-17T23:20:31.804292+00:00
-- url     : https://prove2.me/theorems/5b151f60-abfd-5743-bb3e-533cee600f78
-- title:
--   The Schatten norm as an attained maximum of linear forms bounded by column lengths
-- statement:
--   Let $H$ be any finite-dimensional real inner-product space, $p\ge2$, and $N_p$ the unnormalized Schatten norm. For each orthonormal basis $b$, set
--   $$
--    M_b(X)=\left(\sum_i\|Xb_i\|_2^p\right)^{1/p}.
--   $$
--   Then $M_b(X)\le N_p(X)$ for every endomorphism $X$. Moreover, for every endomorphism $T$, one can choose a basis $b$ and a real linear functional $f$ on the space of endomorphisms such that
--   $$
--    f(X)\le M_b(X)\quad\text{for every }X,\qquad f(T)=N_p(T).
--   $$
--   In particular, one may choose the basis and functional separately for each pair sum in the Hlawka inequality. Neither invertibility nor a positive dimension is needed.
-- source:
--   Matrix Hlawka mission https://prove2.me/missions/49b70bc2-47db-4a02-9c0e-09cb693faab8 • Real symmetric reduction https://prove2.me/theorems/f23e26b6-a96a-4703-a78f-9238713ef33a. New formulation by Codex, drawing on Ezzeri Esa’s Schatten and cyclic definitions and the Prove2Me diagonal campaign.

import Definitions.hex_75.hex_e3.Def_HlawkaSchatten_SchattenNorm

open HlawkaSchatten

theorem HlawkaSchatten.SchattenSharpness.schatten_column_support
    (p : ℝ) (hp : 2 ≤ p) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    (∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H) (X : H →ₗ[ℝ] H),
        (∑ i, ‖X (b i)‖ ^ p) ^ (1 / p) ≤ schattenPNorm p X) ∧
    (∀ T : H →ₗ[ℝ] H, ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
      (f : (H →ₗ[ℝ] H) →ₗ[ℝ] ℝ),
        (∀ X, f X ≤ (∑ i, ‖X (b i)‖ ^ p) ^ (1 / p)) ∧ f T = schattenPNorm p T) := by sorry
