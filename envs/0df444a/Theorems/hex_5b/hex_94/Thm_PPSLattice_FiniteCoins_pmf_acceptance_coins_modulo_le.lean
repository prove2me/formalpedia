-- Prove2me | Theorems.hex_5b.hex_94.Thm_PPSLattice_FiniteCoins_pmf_acceptance_coins_modulo_le
-- name    : PPSLattice.FiniteCoins.pmf_acceptance_coins_modulo_le
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:26:36.071709+00:00
-- url     : https://prove2.me/theorems/5b94ecbd-d869-5a0d-8b5f-8d2f66d183b6
-- title:
--   Finite fair-coin range sampling has an exponentially small test bias
-- statement:
--   For a nonempty range of size m, sample a uniform bit string with ceiling log-base-two of m plus lambda bits. Decode its little-endian value and reduce modulo m. For every Boolean test, the difference in acceptance probability between this law and the uniform law on the range is at most 2 to the power negative lambda.
-- source:
--   Finite-coin realization of Construction 4.6 in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, §4.3, pp. 20–23.

import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_11.hex_ad.Def_PPSLattice_decBin
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem pmf_acceptance_coins_modulo_le (m lam : ℕ) [NeZero m] (test : Fin m → Bool) :
    let k := Nat.clog 2 m + lam
    let approximate := (AvgPHETH.uniformDist k).map (fun w =>
      test ⟨decBin w % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩)
    let ideal := (PMF.uniformOfFintype (Fin m)).map test
    |(approximate true).toReal - (ideal true).toReal| ≤ (1 : ℝ) / (2 ^ lam : ℕ) := by sorry

end PPSLattice.FiniteCoins
