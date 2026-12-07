-- Prove2me | Theorems.hex_95.hex_71.Thm_QCatCVQC_theorem_7
-- name    : QCatCVQC.theorem_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:59.581437+00:00
-- url     : https://prove2.me/theorems/9571a234-cff1-5075-bdfb-6f20120cd874
-- title:
--   Theorem 7 — dual-mode trapdoor functions with state recovery from LWE
-- statement:
--   For every polynomially bounded $N=N(\lambda)$ there is a dual-mode trapdoor function family with $(1-2^{-\lambda})$-state recovery for $X=\{0,1\}^N$, assuming post-quantum decisional $\mathsf{LWE}_{n,m,q,D_{\mathbb Z,\sigma}}$ with the parameters of Section 4.1. Its conditional failure $\beta$ is negligible and $\nu_{\mathrm{recovery}},\nu_{\mathrm{injective}}\le2^{-8\kappa}$ with the internal parameter $\kappa=\lambda+\lceil\log_2(N+1)\rceil+\kappa_0$.
--
--   This is the primitive behind the witness-preserving NP argument (Theorem 9) and the gentle compiler (Theorem 10).
--
--   Differences from the source:
--   - reading: post-quantum LWE with superpolynomial modulus-to-noise ratio → UnderLWE: for every sufficiently large c₀, decisional LWE with n = κ², m = ⌈c₀ n log₂ q⌉, σ = n is hard for every choice of primes 2^{8κ} ≤ q < 2^{8κ+1}; reason: the assumption of Section 4.1 (p. 26), which is the one the paper invokes
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - encoding: QPT honest algorithms → hypothesis IsUniversal G on the gate set; reason: efficient honest provers are built over a universal gate set
--   - reading: the internal parameter κ specified there → κ = λ + ⌈log₂(N(λ)+1)⌉ + κ₀ for some constant κ₀; reason: the choice at the end of the proof of Claim 1 (p. 28)
--   - reading: Definition 10's randomness domain R → membership r ∈ R (positive mass) is decidable in polynomial time (a clause of IsDMTF); reason: Construction 2's PPT verifier checks r_i, r_j ∈ R (p. 30) and the relation of L_NDCVQC (6) is an NP relation only if R is recognizable; Construction 1's R = Z_q^n × C is decidable in polynomial time
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 22 (PDF 25), Theorem 7; p. 28 (PDF 31), choice of κ

import Mathlib
import Definitions.hex_7a.hex_14.Def_QCatCVQC_DMTF_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Theorem 7** (arXiv:2602.09282v2, p. 22, PDF 25). For every polynomially bounded `N = N(λ)`, there
exists a dual-mode trapdoor function family with `(1 − 2^{−λ})`-state recovery for `X = {0,1}^N`,
assuming post-quantum decisional `LWE_{n,m,q,D_{ℤ,σ}}` with the parameters of Section 4.1. The
conditional failure `β` is negligible and `ν_mode ≤ 2^{−8κ}` for both modes, with the internal
parameter `κ = λ + ⌈log₂(N + 1)⌉ + κ₀` (proof of Claim 1, p. 28). -/
theorem theorem_7 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) (N : ℕ → ℕ)
    (hN : PolyBounded N) :
    UnderLWE G (∃ F : DMTF G, F.N = N ∧ F.StateRecovery (fun l => 1 / 2 ^ l) ∧
      ∃ κ₀ : ℕ, ∀ l, F.νrec l ≤ 1 / 2 ^ (8 * (l + Nat.clog 2 (N l + 1) + κ₀)) ∧
        F.νinj l ≤ 1 / 2 ^ (8 * (l + Nat.clog 2 (N l + 1) + κ₀))) := by sorry

end QCatCVQC
