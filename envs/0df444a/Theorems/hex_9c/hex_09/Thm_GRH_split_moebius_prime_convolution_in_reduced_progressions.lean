-- Prove2me | Theorems.hex_9c.hex_09.Thm_GRH_split_moebius_prime_convolution_in_reduced_progressions
-- name    : GRH.split_moebius_prime_convolution_in_reduced_progressions
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T07:52:54.109743+00:00
-- url     : https://prove2.me/theorems/9c095af3-a010-4c8f-98d8-8449f892b7d8
-- title:
--   Two-sided divisor cutoff for the logarithmic Möbius progression sum
-- statement:
--   For each reduced class and each positive cutoff parameter Y, split the identity for the sum of μ(n) log n at D=floor(N/Y). The resulting upper bound is the absolute coprime harmonic main term at D, the sum of absolute prime progression errors for d≤D, and a Mangoldt-weighted sum of Möbius progression bounds at floor(N/e) and D for e≤Y.
-- source:
--   Supporting the centered Möbius bilinear bound requested at https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 . The unsplit reduced progression identity is used in https://prove2.me/submissions/4d533917-50b3-4cbf-b455-dd27fe23cce9 .

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum GRH.LogMoments

theorem GRH.split_moebius_prime_convolution_in_reduced_progressions (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (N Y : ℕ) (hY : 0 < Y) :
    let D := N/Y
    |residueLog (a : ZMod q) N| ≤
      ((N : ℝ)/q.totient) * |GRH.reducedMoebiusHarmonic q D| +
      (∑ d ∈ Ioc 0 D, |psi (divided a d : ZMod q) (N/d) - (N:ℝ)/d/q.totient|) +
      ∑ e ∈ Ioc 0 Y, ArithmeticFunction.vonMangoldt e *
        (|residue (divided a e : ZMod q) (N/e)| + |residue (divided a e : ZMod q) D|) := by sorry
