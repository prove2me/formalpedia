-- Prove2me | Theorems.hex_4e.hex_59.Thm_QCatCVQC_theorem_11
-- name    : QCatCVQC.theorem_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:56.502475+00:00
-- url     : https://prove2.me/theorems/4e59b8fb-8d84-5cfb-b3eb-dd1153d97333
-- title:
--   Theorem 11 — single-copy, witness-preserving classical verification of QMA
-- statement:
--   Fix $\mathcal L\in\mathsf{QMA}_{a,b}$ with QMA verifier $V_{\mathsf{QMA}}$, $a-b\ge1/\mathrm{poly}(|x|)$, and a polynomial $q$ bounding the instance length. There is a CVQC protocol $(P,V)$ for $\mathcal L$ w.r.t. $V_{\mathsf{QMA}}$ — a quantum prover with one copy of the witness and a classical PPT verifier — such that, for $\lambda<n=|x|\le q(\lambda)$:
--
--   1. **Computational soundness**: negligible soundness error, assuming post-quantum LWE with superpolynomial modulus-to-noise ratio.
--   2. **Completeness**: for every negligible $\mu_1$ there is a negligible $\mu_2$ such that every single witness $|w\rangle$ with $\Pr[V_{\mathsf{QMA},x}(|w\rangle)=1]\ge1-\mu_1(\lambda)$ is accepted with probability $\ge1-\mu_2(\lambda)$.
--   3. **Witness preserving**: every normalized joint input $|\tilde w\rangle_{\mathcal A,\mathcal B}$ with $\langle\tilde w|(M_x\otimes I_{\mathcal B})|\tilde w\rangle\ge1-\mu_1(\lambda)$ satisfies
--
--   $$\Pr_{(\rho,b)}\Big[\tfrac12\big\|\rho-|\tilde w\rangle\langle\tilde w|\big\|_1\le\mu_3(\lambda)\Big]\ge1-\mu_2(\lambda),$$
--
--   $\rho$ the residual joint state conditioned on the randomness and outcomes, $P$ acting only on $\mathcal A$.
--   4. **Complexity**: rounds, communication and computation $\mathrm{poly}(\lambda,|x|)$.
--   5. **Argument of knowledge up to complex conjugation**: an $\eta$-argument of quantum knowledge for $\mathcal R_\pm$ (run $V_{\mathsf{QMA}}$ if the extracted bit is $0$, its entrywise complex conjugate if $1$), $\eta=1/p(\lambda)$.
--
--   The protocol is built with the LWE constant $c_0$ of Section 4.1 (any sufficiently large $c_0$); completeness, witness preservation and complexity hold unconditionally, soundness and the argument of knowledge under the LWE assumption for that $c_0$. The negligible bounds depend on $q$ and $V_{\mathsf{QMA}}$ and, for computational guarantees, on the efficient prover, uniformly over instances and advice states.
--
--   Differences from the source:
--   - reading: computational soundness (and the argument of knowledge) assuming post-quantum LWE with superpolynomial modulus-to-noise ratio → for every sufficiently large c₀ there is a protocol with completeness, witness preservation and complexity unconditionally, and with negligible soundness and the argument of knowledge whenever decisional LWE with n = κ², m = ⌈c₀ n log₂ q⌉, σ = n is hard for every choice of primes 2^{8κ} ≤ q < 2^{8κ+1}; reason: the assumption of Section 4.1 (p. 26), which the paper invokes; the theorem attaches it to the soundness bullet, and the knowledge bullet is an argument (computational), so both computational guarantees carry it
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - encoding: QPT honest algorithms → hypothesis IsUniversal G on the gate set; reason: efficient honest provers are built over a universal gate set
--   - reading: computational soundness s (soundness error negl(λ)) → acceptance at most s + ν_{P*}(λ) with ν negligible for each QPT prover; reason: computational guarantees allow a negligible loss depending on the efficient prover (p. 44); s + negl and s denote the same predicate
--   - reading: instance quantifiers → instances with λ < |x| ≤ q(λ); reason: 'All of the above holds for λ < n = |x| ≤ q(λ)' (p. 44)
--   - reading: Pr[V_QMA,x(1^λ,|w⟩) = 1] = 1 − μ₁(λ) and Pr[(P(|w⟩),V)(1^λ,x) = 1] = 1 − μ₂(λ) → ≥ 1 − μ₁(λ) and ≥ 1 − μ₂(λ); reason: exact equality cannot be meant for arbitrary witnesses
--   - reading: witness preserving 'for every x ∈ L' → for every x ∈ L_yes; reason: as in Definition 13
--   - reading: rounds, communication and computation poly(λ, |x|) → PPT verifier and strict polynomial-time uniformly generated honest prover; reason: the honest prover of the construction has no variable-time loops
--   - encoding: η = 1/p(λ) → η = 1/(p(λ) + 1); reason: avoids division by zero at p(λ) = 0; same class of functions
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 43-44 (PDF 46-47), Theorem 11

import Mathlib
import Definitions.hex_8a.hex_8b.Def_QCatCVQC_Amp_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Theorem 11** (arXiv:2602.09282v2, pp. 43–44, PDF 46–47). Fix any `L ∈ QMA_{a,b}` with a QMA verifier
`V_QMA`, where `a − b ≥ 1/poly(|x|)`, and a polynomial `q` bounding the instance length. Then there exists
a CVQC protocol `(P, V)` for `L` w.r.t. `V_QMA` with:
* computational soundness: `negl(λ)` soundness error, assuming post-quantum LWE with superpolynomial
  modulus-to-noise ratio;
* completeness: for every negligible `μ₁` there is a negligible `μ₂` such that for every `x ∈ L_yes` and
  every single witness `|w⟩` with `Pr[V_{QMA,x}(|w⟩) = 1] ≥ 1 − μ₁(λ)`,
  `Pr[(P(|w⟩), V)(1^λ, x) = 1] ≥ 1 − μ₂(λ)`;
* witness preserving (Definition 13): every normalized joint input `|w̃⟩_{A,B}` with
  `⟨w̃|(M_x ⊗ I_B)|w̃⟩ ≥ 1 − μ₁(λ)` is left within trace distance `μ₃(λ)` (conditionally on the protocol
  randomness and outcomes) except with probability `μ₂(λ)`, `P` acting only on `A`;
* complexity: rounds, communication and computation `poly(λ, |x|)`;
* `η`-argument of knowledge up to complex conjugation: an `η`-classical argument of quantum knowledge
  (Definition 6) for the relation `R_±` (run `V_QMA` if the extracted bit is `0`, its entrywise complex
  conjugate if `1`), `η = 1/p(λ)` for a polynomial `p`.
All of this for `λ < n = |x| ≤ q(λ)`; the negligible bounds depend on `q`, `V_QMA` and, for the
computational guarantees, on the efficient prover, uniformly over instances and advice states.

The protocol is built with the LWE parameter constant `c₀` of Section 4.1 (any sufficiently large
`c₀`); completeness, witness preservation and complexity hold unconditionally, and the two
computational guarantees (soundness, argument of knowledge) hold assuming the LWE hardness of
Section 4.1 for that `c₀`. -/
theorem theorem_11 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) (L : PromiseLang)
    (Vq : QMAVerifier G) (a b : ℕ → ℝ) (hdec : Vq.Decides L a b) (hgap : InvPolyLB fun n => a n - b n)
    (q : Polynomial ℕ) :
    ∃ c₀' : ℝ, ∀ c₀ : ℝ, c₀' ≤ c₀ → ∃ Pc : Protocol G,
      (∀ l x, Pc.inLen l x = Vq.wlen x.length ∧ Pc.wOff l x = 0) ∧
      -- completeness with a single witness
      (∀ μ₁ : ℕ → ℝ, Negligible μ₁ → ∃ μ₂ : ℕ → ℝ, Negligible μ₂ ∧
        ∀ l x, x ∈ L.yes → l < x.length → x.length ≤ q.eval l →
          ∀ w : Bits (Vq.wlen x.length) → ℂ, IsUnitVec w → 1 - μ₁ l ≤ expect (Vq.M x) w →
            1 - μ₂ l ≤ accP Pc.V l x (Pc.P l x) (Pc.initJoint l x _ (R := Unit) fun p => w p.1)) ∧
      -- witness preserving
      WitnessPreserving Pc Vq L (fun l n => l < n ∧ n ≤ q.eval l) ∧
      -- complexity
      VerifierPPT Pc.V ∧ ProverStrict Pc ∧
      -- under the LWE assumption of Section 4.1 (with the construction's constant `c₀`):
      (LWESec41 G c₀ →
        -- computational soundness
        SoundNegl (G := G) Pc.V L (fun l n => l < n ∧ n ≤ q.eval l) (fun _ _ => 0) ∧
        -- argument of knowledge up to complex conjugation
        ∃ p : Polynomial ℕ, IsAoK (G := G) Pc.V Vq.relPM (fun l n => l < n ∧ n ≤ q.eval l)
          (fun l _ => 1 / (((p.eval l : ℕ) : ℝ) + 1))) := by sorry

end QCatCVQC
