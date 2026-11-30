-- Prove2me | Theorems.hex_9b.hex_3d.Thm_HMBinPacking_oracle_composition_parameter_bound
-- name    : HMBinPacking.oracle_composition_parameter_bound
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T13:19:10.392036+00:00
-- url     : https://prove2.me/theorems/9b3d5913-b49b-53a0-ac0f-ad2ef903f298
-- title:
--   The double-exponential parameter bound for composing the packing oracles
-- statement:
--   Let $D=(d+1)d^d$, $\sigma=D+2L+7$, $t=2^{kD^3}\sigma^k$, and $s=2^{kd^3}(L+t)^k$. For every pair of fixed exponents $k,p$, there is an exponent $c$ such that $(t+1)(s+L+t+\sigma+1)^p\le 2^{d^{cd}}L^c$ for every encoded packing instance, including $d=1$.
-- source:
--   Koana and Kumabe, High-Multiplicity Bin Packing is FPT, proof of Theorem 1 combining the costs in Lemmas 5 and 8.

import Mathlib
import Definitions.hex_04.hex_93.Def_HMBinPacking_ILP
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding

namespace HMBinPacking

theorem oracle_composition_parameter_bound (k p : ℕ) :
    ∃ c : ℕ, ∀ I : Instance,
      let d := I.d
      let L := inputLength I
      let σ := D I + 2 * L + 7
      let t := 2 ^ (k * (D I) ^ 3) * σ ^ k
      let s := 2 ^ (k * d ^ 3) * (L + t) ^ k
      (t + 1) * (s + L + t + σ + 1) ^ p ≤ 2 ^ (d ^ (c * d)) * L ^ c := by sorry

end HMBinPacking
