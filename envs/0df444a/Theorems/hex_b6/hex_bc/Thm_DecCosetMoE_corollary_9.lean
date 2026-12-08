-- Prove2me | Theorems.hex_b6.hex_bc.Thm_DecCosetMoE_corollary_9
-- name    : DecCosetMoE.corollary_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:11:43.319254+00:00
-- url     : https://prove2.me/theorems/b6bc6b53-69be-5886-8407-b15b286de9da
-- title:
--   Corollary 9 (Identical-uniform oracular unpredictability-style copy protection)
-- statement:
--   Assume post-quantum iO and post-quantum one-way functions. Let $\ell_{in}=\lambda^\epsilon$ and $m\in\omega(\log\lambda)$, and suppose Circ is two-point unpredictability-style puncturable for the identical-uniform sampler. Then there is a copy-protection scheme for Circ with oracular unpredictability-style security for that sampler.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - reading: a fixed universal gate set (implicit) → every gate set G that is universal and contains H and T exactly (IsStdGateSet); reason: the constructions apply Hadamard transforms and reversible classical computation exactly; Clifford+T is such a gate set
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - reading: post-quantum one-way functions (not defined in the paper) → IsPQOWF: deterministic polynomial-time f with negligible inversion probability for QPT inverters on uniform inputs; reason: standard definition (§3.1: "one-way functions means post-quantum secure one-way functions")
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - encoding: ℓin = λ^ϵ → ℓin(λ) = ⌈λ^ϵ⌉; reason: lengths are natural numbers
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Corollary 9, p. 97

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Corollary 9 (Identical-uniform oracular unpredictability-style copy protection)**
(arXiv:2608.18841v2, Corollary 9, p. 97). Assume post-quantum iO and post-quantum one-way
functions. Let `ℓin = λ^ϵ` (`ϵ > 0`, rounded up) and `m ∈ ω(log λ)`, and suppose `Circ` is two-point
unpredictability-style puncturable for the identical-uniform sampler (`x ← X_λ` uniform, output
`(x, x)`). Then there exists a copy-protection scheme for `Circ` satisfying oracular
unpredictability-style security for that sampler. -/
theorem corollary_9 (G : GateSet) (hG : IsStdGateSet G) (hiO : IOExists G) (hOWF : OWFExists G)
    (ε : ℝ) (hε : 0 < ε) (K : KeyedClass) (hK : K.PolySize)
    (hlin : ∀ lam : ℕ, K.lin lam = ⌈(lam : ℝ) ^ ε⌉₊) (hlout : PolyBounded K.lout) (Dk Samp : QAlg G)
    (hDk : ∀ lam, ∀ k ∈ (Dk.outDist noO (unary lam)).support, k ∈ K.keys lam)
    (hSamp : ∀ lam, Samp.outDist noO (unary lam) = diagDist (unifX K.lin) lam)
    (hm : SuperLog K.lout)
    (hpunct : ∃ (punct : BCirc → List Str → BCirc) (sz : ℕ → ℕ), PolyBounded sz ∧
      UnpPuncturable G K Dk Samp punct sz) :
    ∃ CP : UPOScheme, IsCP G CP K.mem ∧ UnpCPSecure G true CP K Dk Samp := by sorry

end DecCosetMoE
