-- Prove2me | Theorems.hex_a6.hex_34.Thm_DecCosetMoE_theorem_13
-- name    : DecCosetMoE.theorem_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:51:13.020803+00:00
-- url     : https://prove2.me/theorems/a634fe9c-a305-5645-920f-1c9db8d52ffb
-- title:
--   Theorem 13 (Strong search does not imply strong CPA)
-- statement:
--   Assuming post-quantum iO and post-quantum one-way functions, there exists an SDE scheme with superlogarithmic (polynomially bounded) message length that is strong-search secure but not strong-CPA secure.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - reading: a fixed universal gate set (implicit) → every gate set G that is universal and contains H and T exactly (IsStdGateSet); reason: the constructions apply Hadamard transforms and reversible classical computation exactly; Clifford+T is such a gate set
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - reading: post-quantum one-way functions (not defined in the paper) → IsPQOWF: deterministic polynomial-time f with negligible inversion probability for QPT inverters on uniform inputs; reason: standard definition (§3.1: "one-way functions means post-quantum secure one-way functions")
--   - reading: "assume post-quantum secure iO" (Definition 4) → IOExists: a perfectly correct PPT obfuscator for all classical circuits secure against QPT samplers and adversaries; reason: Definition 4 with the class of all polynomial-size circuits
--   - reading: message length unspecified in the theorem → superlogarithmic and polynomially bounded message length in the conclusion; reason: §4.3 standing assumption for every statement about search security (p. 34); M = {0,1}^{p(λ)} (§3.1)
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 13, p. 37

import Mathlib
import Definitions.hex_b6.hex_5c.Def_DecCosetMoE_SDE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 13 (Strong search does not imply strong CPA)** (arXiv:2608.18841v2, Theorem 13,
p. 37). Assuming post-quantum-secure iO and post-quantum-secure one-way functions, there exists a
strong-search-secure SDE scheme (with superlogarithmic, polynomially bounded message length, the
standing assumption of §4.3) that is not strong-CPA secure. -/
theorem theorem_13 (G : GateSet) (hG : IsStdGateSet G) (hiO : IOExists G) (hOWF : OWFExists G) :
    ∃ S : SDEScheme, S.IsSDE G ∧ SuperLog S.msgLen ∧ PolyBounded S.msgLen ∧
      StrongSearchSecure G S ∧ ¬ StrongCpaSecure G S := by sorry

end DecCosetMoE
