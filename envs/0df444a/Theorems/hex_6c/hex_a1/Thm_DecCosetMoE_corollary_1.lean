-- Prove2me | Theorems.hex_6c.hex_a1.Thm_DecCosetMoE_corollary_1
-- name    : DecCosetMoE.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:49:05.813676+00:00
-- url     : https://prove2.me/theorems/6ca11a92-d1c6-50c3-8c97-cc1883f76caa
-- title:
--   Corollary 1 (Strong CPA implies strong search)
-- statement:
--   For every SDE scheme with superlogarithmic message length, strong-CPA security implies strong-search security (Definition 20).
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Corollary 1, p. 37

import Mathlib
import Definitions.hex_b6.hex_5c.Def_DecCosetMoE_SDE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Corollary 1 (Strong CPA implies strong search)** (arXiv:2608.18841v2, Corollary 1, p. 37).
For superlogarithmic message length, strong-CPA security implies strong-search security. -/
theorem corollary_1 (G : GateSet) (S : SDEScheme) (hS : S.IsSDE G) (hm : SuperLog S.msgLen)
    (h : StrongCpaSecure G S) : StrongSearchSecure G S := by sorry

end DecCosetMoE
