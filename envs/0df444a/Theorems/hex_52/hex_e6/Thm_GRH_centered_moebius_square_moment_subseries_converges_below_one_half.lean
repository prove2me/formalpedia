-- Prove2me | Theorems.hex_52.hex_e6.Thm_GRH_centered_moebius_square_moment_subseries_converges_below_one_half
-- name    : GRH.centered_moebius_square_moment_subseries_converges_below_one_half
-- status  : Open
-- author  : @scuba8684
-- created : 2026-11-27T09:22:05.565031+00:00
-- url     : https://prove2.me/theorems/52e66b66-c192-43e1-b401-90bb2586af6e
-- title:
--   Convergence of the square-order logarithmic moment subseries below one half
-- statement:
--   Open estimate. For each fixed positive modulus q, each reduced residue a and every 0<t<1/2, show that the sum over j of M_(j²)(q,a) t^(j²)/(j²)! is finite. Each individual moment is finite.
-- source:
--   Supporting the centered Möbius bilinear power bound requested at https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 and its logarithmic moment condition at https://prove2.me/theorems/dc075733-a4ad-495a-b1aa-86b9b3f4b395 .

import Definitions.hex_f8.hex_5d.Def_GRH_ExponentialMoebius

open GRH.LogMoments

theorem GRH.centered_moebius_square_moment_subseries_converges_below_one_half :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ t : ℝ, 0<t → t<1/2 →
      Summable (fun j : ℕ => moment q a (j^2) * t^(j^2) / ((j^2).factorial : ℝ)) := by sorry
