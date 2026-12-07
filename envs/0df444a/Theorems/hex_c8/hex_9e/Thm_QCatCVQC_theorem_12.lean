-- Prove2me | Theorems.hex_c8.hex_9e.Thm_QCatCVQC_theorem_12
-- name    : QCatCVQC.theorem_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:45.091487+00:00
-- url     : https://prove2.me/theorems/c89e2ea0-8a77-5392-94cc-1637d57b80fc
-- title:
--   Theorem 12 — CVQC from a ZX Hamiltonian (implicit in [Mah18])
-- statement:
--   Assuming post-quantum LWE with superpolynomial modulus-to-noise ratio, for every ZX Hamiltonian $H$ with $1-\mathrm{negl}(\lambda)$ completeness and soundness error $1-g$, $g\ge1/\mathrm{poly}(\lambda,|x|)$, there is a CVQC protocol with $1-\mathrm{negl}(\lambda)$ completeness and $(\eta,s)$-testable soundness using the same witnesses as $H$, where
--
--   $$\eta=g^2/16,\qquad s=1-g/4,$$
--
--   for sufficiently large security parameters. The test branch accepts the honest prover with probability $1$.
--
--   Differences from the source:
--   - reading: post-quantum LWE with superpolynomial modulus-to-noise ratio → UnderLWE: for every sufficiently large c₀, decisional LWE with n = κ², m = ⌈c₀ n log₂ q⌉, σ = n is hard for every choice of primes 2^{8κ} ≤ q < 2^{8κ+1}; reason: the assumption of Section 4.1 (p. 26), which is the one the paper invokes
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - encoding: QPT honest algorithms → hypothesis IsUniversal G on the gate set; reason: efficient honest provers are built over a universal gate set
--   - reading: instance quantifiers → instances with |x| ≤ q(λ) for a fixed polynomial q; reason: the convention of Section 3.4 (p. 17)
--   - reading: a ZX Hamiltonian with 1 − negl completeness and soundness error 1 − g → a uniformly generated family of X/Z-diagonal projector terms; on YES instances some state is rejected by the uniform-term test with negligible probability; on NO instances every state is rejected with probability ≥ g; reason: read through Theorem 13's uniform-term test (rejection Tr(Hρ)/M)
--   - reading: using the same witnesses as H → the honest prover's input is a state of H's qubits; completeness holds for every state the test rejects with negligible probability; reason: the honest prover commits the Hamiltonian witness
--   - reading: for sufficiently large security parameters → testable soundness with a threshold per prover (TestableSoundEv); reason: explicit quantifier
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 44 (PDF 47), Theorem 12; pp. 44-45, proof sketch

import Mathlib
import Definitions.hex_8a.hex_8b.Def_QCatCVQC_Amp_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Theorem 12 (Implicit in [Mah18])** (arXiv:2602.09282v2, p. 44, PDF 47). Assuming the post-quantum
hardness of LWE with superpolynomial modulus-to-noise ratio, for every ZX Hamiltonian `H` with
`1 − negl(λ)` completeness and soundness error `1 − g`, `g ≥ 1/poly(λ, |x|)`, there exists a CVQC
protocol with `1 − negl(λ)` completeness and `(η, s)`-testable soundness (Definition 7) using the same
witnesses as `H`, where `η = g²/16`, `s = 1 − g/4`, for sufficiently large security parameters.

The ZX Hamiltonian is read through the uniform-term test: on `x ∈ L_yes` some state is rejected with
negligible probability, on `x ∈ L_no` every state is rejected with probability `≥ g`; the CVQC's honest
prover takes a state of `H`'s qubits, and its completeness holds for every state the test rejects with
negligible probability. Instances `|x| ≤ q(λ)`. -/
theorem theorem_12 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) (L : PromiseLang)
    (q : Polynomial ℕ) (H : ZXHam) (kloc : ℕ) (hH : H.IsEfficient kloc) (g : ℕ → ℕ → ℝ)
    (hg : InvPolyLB2 g ∧ ∀ l n, g l n ≤ 1)
    (hcomp : ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ l x, x ∈ L.yes → x.length ≤ q.eval l →
      ∃ ρ, IsDensity ρ ∧ H.rej l x ρ ≤ μ l)
    (hsound : ∀ l x, x ∈ L.no → x.length ≤ q.eval l → ∀ ρ, IsDensity ρ → g l x.length ≤ H.rej l x ρ) :
    UnderLWE G (∃ Pc : Protocol G,
      VerifierPPT Pc.V ∧ ProverStrict Pc ∧ (∀ l x, Pc.inLen l x = H.N l x ∧ Pc.wOff l x = 0) ∧
      (∀ μ₁ : ℕ → ℝ, Negligible μ₁ → ∃ μ₂ : ℕ → ℝ, Negligible μ₂ ∧
        ∀ l x, x ∈ L.yes → x.length ≤ q.eval l → ∀ ρ : Matrix (Bits (H.N l x)) (Bits (H.N l x)) ℂ,
          IsDensity ρ → H.rej l x ρ ≤ μ₁ l → 1 - μ₂ l ≤ accP Pc.V l x (Pc.P l x) (Pc.initMixed l x _ ρ)) ∧
      TestPerfect Pc H.N L (fun l n => n ≤ q.eval l) ∧
      TestableSoundEv (G := G) Pc.V L (fun l n => n ≤ q.eval l)
        (fun l n => g l n ^ 2 / 16) (fun l n => 1 - g l n / 4)) := by sorry

end QCatCVQC
