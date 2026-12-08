-- Prove2me | Theorems.hex_54.hex_93.Thm_DecCosetMoE_corollary_7
-- name    : DecCosetMoE.corollary_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:07:52.118153+00:00
-- url     : https://prove2.me/theorems/54935d11-4b27-53e8-ba09-bc3b63e5be76
-- title:
--   Corollary 7 (Unpredictability-style copy protection with correlated challenges)
-- statement:
--   Assume post-quantum iO and the quantum hardness of LWE. Let $c>0$, let $\mathrm{Samp}_{CP}$ be a QPT sampler whose two challenge-point marginals have min-entropy at least $\lambda^c$, and let Circ have output length $m\in\omega(\log\lambda)$ and satisfy Definition 42. Then there is a copy-protection scheme for Circ with unpredictability-style security for $(D_{Circ},\mathrm{Samp}_{CP})$.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - reading: a fixed universal gate set (implicit) → every gate set G that is universal and contains H and T exactly (IsStdGateSet); reason: the constructions apply Hadamard transforms and reversible classical computation exactly; Clifford+T is such a gate set
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - reading: the quantum hardness of LWE (never defined in the paper) → LWELossy: the conclusion of Theorem 11 (injective/lossy families with ℓimg ≤ λ^{2c/3} for every c > 0 and polynomially bounded ℓin ≥ λ^c); reason: the paper uses LWE only through Theorem 11 (p. 26); LWE implies LWELossy by Theorem 11, so the Lean statement implies the printed one
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Corollary 7, p. 96

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Corollary 7 (Unpredictability-style copy protection with correlated challenges)**
(arXiv:2608.18841v2, Corollary 7, p. 96). Assume post-quantum iO and the quantum hardness of LWE
(read as Theorem 11's injective/lossy functions). Let `c > 0`, let `Samp_CP` be any QPT sampler whose
two challenge-point marginals have min-entropy at least `λ^c`, and let `Circ` (a polynomial-size
keyed class with efficiently samplable keys) have output length `m ∈ ω(log λ)` and satisfy
Definition 42. Then there exists a copy-protection scheme for `Circ` satisfying unpredictability-
style security for `(D_Circ, Samp_CP)`. -/
theorem corollary_7 (G : GateSet) (hG : IsStdGateSet G) (hiO : IOExists G) (hLWE : LWELossy G)
    (c : ℝ) (hc : 0 < c) (K : KeyedClass) (hK : K.PolySize) (hlin : PolyBounded K.lin)
    (hlout : PolyBounded K.lout) (Dk Samp : QAlg G)
    (hDk : ∀ lam, ∀ k ∈ (Dk.outDist noO (unary lam)).support, k ∈ K.keys lam)
    (hSamp : ∀ lam, ∀ ω ∈ (Samp.outDist noO (unary lam)).support, ω = tup [comp ω 0, comp ω 1] ∧
      (comp ω 0).length = K.lin lam ∧ (comp ω 1).length = K.lin lam)
    (hent : ∀ lam : ℕ,
      (lam : ℝ) ^ c ≤ avgMinEnt (Samp.outDist noO (unary lam)) (fun ω => comp ω 0) (fun _ => []) ∧
      (lam : ℝ) ^ c ≤ avgMinEnt (Samp.outDist noO (unary lam)) (fun ω => comp ω 1) (fun _ => []))
    (hm : SuperLog K.lout)
    (hpunct : ∃ (punct : BCirc → List Str → BCirc) (sz : ℕ → ℕ), PolyBounded sz ∧
      UnpPuncturable G K Dk Samp punct sz) :
    ∃ CP : UPOScheme, IsCP G CP K.mem ∧ UnpCPSecure G false CP K Dk Samp := by sorry

end DecCosetMoE
