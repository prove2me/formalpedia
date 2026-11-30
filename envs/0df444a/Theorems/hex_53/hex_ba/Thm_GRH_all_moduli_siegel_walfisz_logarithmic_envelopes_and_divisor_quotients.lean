-- Prove2me | Theorems.hex_53.hex_ba.Thm_GRH_all_moduli_siegel_walfisz_logarithmic_envelopes_and_divisor_quotients
-- name    : GRH.all_moduli_siegel_walfisz_logarithmic_envelopes_and_divisor_quotients
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T07:17:42.831623+00:00
-- url     : https://prove2.me/theorems/53bab46a-e756-5e56-b7d8-0b0c41a18476
-- title:
--   Uniform prime-progression errors of every logarithmic order and a divisor-quotient bound
-- statement:
--   For each integer k ≥ 0, an absolute constant C(k) bounds the Chebyshev progression error times L(m)^k by C(k)(m+1), uniformly in the positive modulus q and the reduced class. The reference main term is (m+1)/φ(q). A second absolute constant bounds the total absolute error at all floor(N/d), measured against N/(dφ(q)), by C N for every N, modulus and family of reduced classes.
-- source:
--   All-moduli estimates for the centered Möbius sum in https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 and the rational-frequency input in https://prove2.me/theorems/3c4c709a-0ebf-5c49-8c21-108fcef7e8b6 . Write L(N)=1+log(N+1). Siegel–Walfisz https://prove2.me/submissions/81593c60-fedd-42b2-9d93-584a56da2a6e and fixed-modulus divisor grouping https://prove2.me/submissions/900dfb38-3b64-471e-808d-d48f2a0c0cfe .

import Definitions.hex_5e.hex_71.Def_GRH_LogarithmicMoebius

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum

theorem GRH.all_moduli_siegel_walfisz_logarithmic_envelopes_and_divisor_quotients :
    (∀ k : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (m : ℕ),
      |psi (a:ZMod q) m-((m:ℝ)+1)/q.totient| * (scale m)^k ≤ C*((m:ℝ)+1)) ∧
    (∃ C : ℝ, 0≤C ∧ ∀ (q : ℕ) [NeZero q] (N : ℕ) (b : ℕ → (ZMod q)ˣ),
      (∑ d ∈ Ioc 0 N, |psi (b d : ZMod q) (N/d) - (N:ℝ)/d/q.totient|) ≤ C*(N:ℝ)) := by sorry
