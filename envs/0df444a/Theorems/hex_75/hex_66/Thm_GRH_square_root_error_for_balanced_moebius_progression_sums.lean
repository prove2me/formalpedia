-- Prove2me | Theorems.hex_75.hex_66.Thm_GRH_square_root_error_for_balanced_moebius_progression_sums
-- name    : GRH.square_root_error_for_balanced_moebius_progression_sums
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T16:46:20.152163+00:00
-- url     : https://prove2.me/theorems/7566e865-29ca-4f4c-83a8-a1f939ceabbd
-- title:
--   Uniform square-root error for balanced Möbius sums in reduced progressions
-- statement:
--   In a reduced class the discrepancy of the short double sum from (N/q)H_q(U)H_q(V) is at most A_q(U)A_q(V), where A_q(T) counts squarefree integers through T coprime to q. With U=V=floor(sqrt(floor(sqrt(N)))), the centered long sum differs from the raw residue sum by at most 3 floor(sqrt(N)). The original centered bilinear sum plus the centered long sum and its original principal correction has magnitude at most 5 floor(sqrt(N)). The raw and balanced one-sided square tests are equivalent at every exponent at least 1/2, also at cofinal factorial levels.
-- source:
--   Formalized for the assigned centered Möbius progression theorem on Prove2Me. Uses the exact two-cutoff identity and the accepted centered remainder.

import Definitions.hex_4e.hex_4b.Def_GRH_BalancedMoebius
open Finset GRH.BalancedMoebius GRH.OneSidedMoebius GRH.FactorialMoebius

theorem GRH.square_root_error_for_balanced_moebius_progression_sums :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ N U V : ℕ,
      |rawShort q a N U V-mainTerm q N U V| ≤ ((active q U).card:ℝ)*(active q V).card) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ N : ℕ,
      let U := N.sqrt.sqrt
      |residue a N-centeredLong q a N U U| ≤ 3*(N.sqrt:ℝ) ∧
      |GRH.centeredMoebiusBilinear q a N+centeredLong q a N U U+mainTerm q N N.sqrt N.sqrt| ≤ 5*(N.sqrt:ℝ)) ∧
    (∀ (q : ℕ) [NeZero q] (θ : ℝ), 1/2≤θ → (upper q θ ↔ largeFactorUpper q θ)) ∧
    (diagonal ↔ cofinal) := by sorry
