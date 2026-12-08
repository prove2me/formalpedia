-- Prove2me | Theorems.hex_d2.hex_36.Thm_DecCosetMoE_theorem_23
-- name    : DecCosetMoE.theorem_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:08.940484+00:00
-- url     : https://prove2.me/theorems/d236e9cb-b855-59a0-acb2-1d1d342a8522
-- title:
--   Theorem 23 (Correlated-challenge-secure SDE)
-- statement:
--   Assume post-quantum iO (used by the construction) and post-quantum one-way functions, and let the message length be polynomially bounded. Then, with its programs padded to a sufficiently large polynomial size, the scheme of §9.1 is a QPT SDE scheme, perfectly correct, SDE-CORR secure (Definition 22), and consequently strong-CPA and CPA+ secure.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - reading: a fixed universal gate set (implicit) → every gate set G that is universal and contains H and T exactly (IsStdGateSet); reason: the constructions apply Hadamard transforms and reversible classical computation exactly; Clifford+T is such a gate set
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - reading: post-quantum one-way functions (not defined in the paper) → IsPQOWF: deterministic polynomial-time f with negligible inversion probability for QPT inverters on uniform inputs; reason: standard definition (§3.1: "one-way functions means post-quantum secure one-way functions")
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - reading: "all circuits compared using iO are padded to the same size" → the membership (and ciphertext) programs are padded to any size at least some polynomial p₀ chosen after the primitives; reason: the hybrids compare circuits of one padded size; the pad must accommodate the hybrid circuits
--   - generalization: the canonical circuits P_{A+s} (and P_{m,r}, Q_0, Q_1) → any deterministic polynomial-time circuit construction with that functionality and a size depending only on λ (and the hard-coded circuits' sizes); reason: the paper fixes no circuit; the canonical one is an instance
--   - reading: "the scheme above" (implicitly an SDE scheme of Definition 13) → the conclusion also asserts that the construction is a QPT SDE scheme (IsSDE); reason: Definition 13 requires QPT algorithms; the theorem calls the construction an SDE scheme
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 23, p. 79

import Mathlib
import Definitions.hex_df.hex_a4.Def_DecCosetMoE_SDEConstr

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 23 (Correlated-challenge-secure SDE)** (arXiv:2608.18841v2, Theorem 23, p. 79).
Assume post-quantum secure iO (the obfuscator `O` of the construction) and post-quantum one-way
functions, and let the message length `m(λ)` be polynomially bounded. Then the scheme of §9.1 —
with its programs padded to a sufficiently large size (some polynomial `p₀`; "all circuits compared
in an iO hybrid are padded to the same size", p. 78) — is a (QPT) SDE scheme, is perfectly correct
and satisfies correlated-challenge decision security (Definition 22); consequently it satisfies
strong CPA and CPA⁺ anti-piracy security. -/
theorem theorem_23 (G : GateSet) (hG : IsStdGateSet G) (O : Obfuscator) (hO : IsIO G O)
    (hOWF : OWFExists G) (msgLen : ℕ → ℕ) (hm : PolyBounded msgLen) :
    ∃ p₀ : Polynomial ℕ, ∀ (mem : MemBuilder) (sz : ℕ → ℕ) (cb : CtBuilder), mem.Valid sz →
      cb.Valid msgLen → (∀ N, p₀.eval N ≤ sz N) →
      (∀ lam a b, p₀.eval (lam + a + b) ≤ cb.size lam a b) →
        (sdeConstr O msgLen mem cb).IsSDE G ∧ (sdeConstr O msgLen mem cb).PerfectlyCorrect ∧
          SDECorrSecure G (sdeConstr O msgLen mem cb) ∧
          StrongCpaSecure G (sdeConstr O msgLen mem cb) ∧
          CpaPlusSecure G (sdeConstr O msgLen mem cb) := by sorry

end DecCosetMoE
