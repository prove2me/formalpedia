-- Prove2me | Theorems.hex_62.hex_e2.Thm_DecCosetMoE_corollary_13
-- name    : DecCosetMoE.corollary_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:13:44.961591+00:00
-- url     : https://prove2.me/theorems/62e286c5-d2d8-52f5-9f14-ea8d94baee6d
-- title:
--   Corollary 13 (Oracular pseudorandomness-style copy protection for PRFs)
-- statement:
--   Assume post-quantum iO and post-quantum one-way functions. Then for every domain $\{0,1\}^{\ell_{in}}$ with $\ell_{in}=\lambda^\epsilon$ (and every polynomially bounded output length) there is a post-quantum puncturable PRF family, given by circuits computing each $F_K$ with keys from PRF.Gen, that has a copy-protection scheme with oracular pseudorandomness-style security for $\mathrm{Samp}^{pr}_{IDU}$.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - reading: a fixed universal gate set (implicit) → every gate set G that is universal and contains H and T exactly (IsStdGateSet); reason: the constructions apply Hadamard transforms and reversible classical computation exactly; Clifford+T is such a gate set
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - reading: post-quantum one-way functions (not defined in the paper) → IsPQOWF: deterministic polynomial-time f with negligible inversion probability for QPT inverters on uniform inputs; reason: standard definition (§3.1: "one-way functions means post-quantum secure one-way functions")
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - encoding: ℓin = λ^ϵ → ℓin(λ) = ⌈λ^ϵ⌉; reason: lengths are natural numbers
--   - generalization: a puncturable PRF family on the domain (output length unspecified) → for every polynomially bounded output length ℓout; reason: puncturable PRFs exist for every polynomial output length (Theorem 8); the statement covers each
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Corollary 13, p. 99

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Corollary 13 (Oracular pseudorandomness-style copy protection for PRFs)**
(arXiv:2608.18841v2, Corollary 13, p. 99). Assume post-quantum iO and post-quantum one-way
functions. Then for every domain `{0,1}^{ℓin(λ)}` with `ℓin = λ^ϵ` (`ϵ > 0`, rounded up) (and every
polynomially bounded output length) there is a post-quantum puncturable PRF family `{F_K}` (with
circuits computing each `F_K`, keys from `PRF.Gen`) having a copy-protection scheme satisfying
oracular pseudorandomness-style security for `Samp^{pr}_{IDU}`. -/
theorem corollary_13 (G : GateSet) (hG : IsStdGateSet G) (hiO : IOExists G) (hOWF : OWFExists G)
    (ε : ℝ) (hε : 0 < ε) (lin lout : ℕ → ℕ) (hlin : ∀ lam : ℕ, lin lam = ⌈(lam : ℝ) ^ ε⌉₊)
    (hlout : PolyBounded lout) :
    ∃ (F : PPRF) (circF : Str → BCirc), IsPPRF G F ∧ F.inLen = lin ∧ F.outLen = lout ∧
      (⟨lin, lout, fun lam => {k | k ∈ (pptDist F.gen (unary lam)).support}, circF⟩ : KeyedClass).PolySize ∧
      (∀ lam, ∀ K ∈ (pptDist F.gen (unary lam)).support, ∀ x : Str, x.length = lin lam →
        (circF K).eval x = F.eval (pair K x)) ∧
      ∀ Dk Du Samp : QAlg G, (∀ lam, Dk.outDist noO (unary lam) = pptDist F.gen (unary lam)) →
        (∀ lam, Du.outDist noO (unary lam) = unifBits (lin lam)) → IsSampPrIDD Samp Du →
        ∃ CP : UPOScheme,
          IsCP G CP (⟨lin, lout, fun lam => {k | k ∈ (pptDist F.gen (unary lam)).support}, circF⟩ : KeyedClass).mem ∧
          PRCPSecure G true CP ⟨lin, lout, fun lam => {k | k ∈ (pptDist F.gen (unary lam)).support}, circF⟩ Dk Samp := by sorry

end DecCosetMoE
