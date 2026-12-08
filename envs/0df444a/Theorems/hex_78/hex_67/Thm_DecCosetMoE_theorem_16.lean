-- Prove2me | Theorems.hex_78.hex_67.Thm_DecCosetMoE_theorem_16
-- name    : DecCosetMoE.theorem_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:52:32.199084+00:00
-- url     : https://prove2.me/theorems/78679e66-8e6a-5642-8dbf-43a57661a172
-- title:
--   Theorem 16 (IDEN-CPA does not imply CPA+)
-- statement:
--   Assuming post-quantum iO and post-quantum one-way functions, there exists a perfectly correct IDEN-CPA-secure SDE scheme with classical encryption (Enc is a classical PPT algorithm) that is not CPA+ secure.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - reading: a fixed universal gate set (implicit) → every gate set G that is universal and contains H and T exactly (IsStdGateSet); reason: the constructions apply Hadamard transforms and reversible classical computation exactly; Clifford+T is such a gate set
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - reading: post-quantum one-way functions (not defined in the paper) → IsPQOWF: deterministic polynomial-time f with negligible inversion probability for QPT inverters on uniform inputs; reason: standard definition (§3.1: "one-way functions means post-quantum secure one-way functions")
--   - reading: "assume post-quantum secure iO" (Definition 4) → IOExists; reason: Definition 4 with the class of all polynomial-size circuits
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 16, p. 44

import Mathlib
import Definitions.hex_b6.hex_5c.Def_DecCosetMoE_SDE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 16 (IDEN-CPA does not imply CPA⁺)** (arXiv:2608.18841v2, Theorem 16, p. 44).
Assuming post-quantum-secure iO and post-quantum-secure one-way functions, there exists a perfectly
correct IDEN-CPA-secure SDE scheme with classical encryption that is not CPA⁺ secure. -/
theorem theorem_16 (G : GateSet) (hG : IsStdGateSet G) (hiO : IOExists G) (hOWF : OWFExists G) :
    ∃ S : SDEScheme, S.IsSDE G ∧ S.PerfectlyCorrect ∧ S.ClassicalEnc ∧ IdenCpaSecure G S ∧
      ¬ CpaPlusSecure G S := by sorry

end DecCosetMoE
