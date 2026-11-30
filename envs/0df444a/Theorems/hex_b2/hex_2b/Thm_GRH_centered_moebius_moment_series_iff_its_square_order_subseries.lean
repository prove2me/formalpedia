-- Prove2me | Theorems.hex_b2.hex_2b.Thm_GRH_centered_moebius_moment_series_iff_its_square_order_subseries
-- name    : GRH.centered_moebius_moment_series_iff_its_square_order_subseries
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T09:20:36.014241+00:00
-- url     : https://prove2.me/theorems/b22b2686-fc3c-4f85-8ad1-1bcef62df96c
-- title:
--   Testing only square orders characterizes the full logarithmic moment series
-- statement:
--   Convergence of the series with terms M_k t^k/k! for every fixed modulus, reduced residue and 0<t<1/2 is equivalent to convergence with only k=j² retained at every such t.
-- source:
--   Supporting the centered Möbius bilinear power bound requested at https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 and its logarithmic moment condition at https://prove2.me/theorems/dc075733-a4ad-495a-b1aa-86b9b3f4b395 . The logarithmic moments were introduced in https://prove2.me/submissions/2ad6b7f0-a265-4372-b4e8-4cd7c9ba0c78 . The boundedness of the individual coefficients follows from https://prove2.me/submissions/82877cff-4a5c-49c0-a73d-73af2b5193d0 .

import Definitions.hex_f8.hex_5d.Def_GRH_ExponentialMoebius

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum GRH.LogMoments GRH.ExponentialMoebius

theorem GRH.centered_moebius_moment_series_iff_its_square_order_subseries :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ t : ℝ, 0<t → t<1/2 →
      Summable (fun k : ℕ => moment q a k*t^k/(k.factorial:ℝ))) ↔
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ t : ℝ, 0<t → t<1/2 →
      Summable (fun j : ℕ => moment q a (j^2)*t^(j^2)/((j^2).factorial:ℝ))) := by sorry
