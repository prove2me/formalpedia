-- Prove2me | Theorems.hex_b7.hex_63.Thm_GRH_unconditional_three_fifths_savings_for_the_full_moebius_moment_transform
-- name    : GRH.unconditional_three_fifths_savings_for_the_full_moebius_moment_transform
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T16:19:36.916428+00:00
-- url     : https://prove2.me/theorems/b76320eb-574c-4818-9df3-087668310e1e
-- title:
--   Unconditional three-fifths savings for the full absolute moment transform
-- statement:
--   At each fixed positive modulus there are d>0 and C≥0 such that the sum of the absolute values of all binomial moments of a residue class, over any initial set of degrees, is at most CD/W_d(D). As a consequence the absolute long-shift correlation is bounded by the number of unit classes times (CD/W_d(D))² plus 4D(2H+1).
-- source:
--   Developed for the Masullo RH specialization and the centered Möbius progression theorem on Prove2Me. Extends the known single-moment three-fifths bound to the absolute sum over all moment orders.

import Definitions.hex_37.hex_5d.Def_GRH_MaximalMoebius
import Definitions.hex_ac.hex_c9.Def_GRH_MoebiusCorrelation
open Finset GRH.BinomialMoebius GRH.MoebiusCorrelation GRH.MaximalMoebius

theorem GRH.unconditional_three_fifths_savings_for_the_full_moebius_moment_transform (q : ℕ) [NeZero q] :
    ∃ d : ℝ, 0<d ∧ ∃ C : ℝ, 0≤C ∧
      (∀ (a : ZMod q) (j L : ℕ),
        (∑ k ∈ range L, ‖moment (classCoeff a) j k‖)*endpointWeight d (scale j) ≤ C*(scale j:ℝ)) ∧
      ∀ j H : ℕ, |far q j H| ≤ ((unitClasses q).card:ℝ)*(C*(scale j:ℝ)/endpointWeight d (scale j))^2+
        4*(scale j:ℝ)*(2*(H:ℝ)+1) := by sorry
