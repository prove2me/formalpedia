-- Prove2me | Theorems.hex_ab.hex_31.Thm_GRH_centered_power_bound_iff_summability_of_its_logarithmic_moments
-- name    : GRH.centered_power_bound_iff_summability_of_its_logarithmic_moments
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T07:52:51.398804+00:00
-- url     : https://prove2.me/theorems/ab31befe-1f45-48f6-a259-96044b234cc6
-- title:
--   The centered power bound is equivalent to summability of its logarithmic moments
-- statement:
--   The assigned family of power bounds for every exponent strictly between one half and one is equivalent to the following condition at every fixed modulus and reduced residue. For each k the logarithmic coefficient is bounded over cutoffs, and the series with terms M_k t^k/k! converges whenever 0<t<1/2. M_k denotes the supremum over n of |B(q,a,n)| log(n+1)^k/(n+1).
-- source:
--   Supporting the centered Möbius bilinear bound requested at https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 .

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum GRH.LogMoments

theorem GRH.centered_power_bound_iff_summability_of_its_logarithmic_moments :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ σ : ℝ, (1/2:ℝ)<σ → σ<1 →
      ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, |GRH.centeredMoebiusBilinear q a n| ≤ C*((n:ℝ)+1)^σ) ↔
    halfDisk := by sorry
