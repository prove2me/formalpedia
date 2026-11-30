-- Prove2me | Theorems.hex_4f.hex_1d.Thm_GRH_cube_root_log_cutoff_for_moebius_prime_progression_errors
-- name    : GRH.cube_root_log_cutoff_for_moebius_prime_progression_errors
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T09:20:43.433064+00:00
-- url     : https://prove2.me/theorems/4f1df73e-a9c3-424a-b8de-9618fac852f5
-- title:
--   A cube-root logarithmic cutoff controls the early prime progression errors
-- statement:
--   For 0<c≤1/2 and u(N)≥8, Y=floor(exp(u(N)²)) satisfies the window inequalities. For positive y the sum of Λ(e)/e up to y is at most 2 log y. For each positive integer A there are c>0 and P such that the sum over d≤N/Y of the absolute prime progression errors at floor(N/d), multiplied by exp(c u(N)), is at most PN whenever q≤u(N)^(2A).
-- source:
--   Supporting the centered Möbius bilinear power bound requested at https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 and its logarithmic moment condition at https://prove2.me/theorems/dc075733-a4ad-495a-b1aa-86b9b3f4b395 . Applies the proved Siegel–Walfisz theorem at https://prove2.me/theorems/49f1274c-362f-4657-98b2-44f7ce4ae50e .

import Definitions.hex_f8.hex_5d.Def_GRH_ExponentialMoebius

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum GRH.LogMoments GRH.ExponentialMoebius

theorem GRH.cube_root_log_cutoff_for_moebius_prime_progression_errors :
    (∀ (c : ℝ), 0<c → c≤1/2 → ∀ n : ℕ, 8≤rootLog n → Window c n) ∧
    (∀ y : ℕ, 0<y → (∑ e ∈ Ioc 0 y, ArithmeticFunction.vonMangoldt e/(e:ℝ)) ≤ 2*Real.log y) ∧
    (∀ A : ℕ, 0<A → ∃ c : ℝ, 0<c ∧ c≤1/2 ∧ ∃ P : ℝ, 0≤P ∧
      ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (n : ℕ), 8≤rootLog n → (q:ℝ) ≤ rootLog n^(2*A) →
        (∑ d ∈ Ioc 0 (n/splitPoint n), |psi (divided a d : ZMod q) (n/d)-(n:ℝ)/d/q.totient|) *
          damping c n ≤ P*n) := by sorry
