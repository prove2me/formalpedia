-- Prove2me | Theorems.hex_71.hex_8f.Thm_QCatCVQC_corollary_2
-- name    : QCatCVQC.corollary_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:56.446488+00:00
-- url     : https://prove2.me/theorems/718fca1d-c579-5456-abc1-9fab66a7053a
-- title:
--   Corollary 2 — single-copy completeness for arbitrary valid witnesses
-- statement:
--   Let $V_{\mathsf{QMA}}$ verify $\mathcal L\in\mathsf{QMA}_{a,b}$ with $0\le b<a\le1$ and $a-b\ge1/\mathrm{poly}$. Assuming post-quantum LWE with superpolynomial modulus-to-noise ratio, there is a single-copy CVQC with negligible computational soundness error such that for every $x\in\mathcal L_{yes}$
--
--   $$\Pr[\mathsf{CVQC}\text{ accepts}\mid|w\rangle]\ge\frac{a-b}{2-a-b}-\mathrm{negl}(\lambda)\quad\text{whenever}\quad\Pr[V_{\mathsf{QMA},x}(|w\rangle)=1]\ge a.$$
--
--   Differences from the source:
--   - reading: post-quantum LWE with superpolynomial modulus-to-noise ratio → UnderLWE: for every sufficiently large c₀, decisional LWE with n = κ², m = ⌈c₀ n log₂ q⌉, σ = n is hard for every choice of primes 2^{8κ} ≤ q < 2^{8κ+1}; reason: the assumption of Section 4.1 (p. 26), which is the one the paper invokes
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - encoding: QPT honest algorithms → hypothesis IsUniversal G on the gate set; reason: efficient honest provers are built over a universal gate set
--   - reading: computational soundness s (soundness error negl(λ)) → acceptance at most s + ν_{P*}(λ) with ν negligible for each QPT prover; reason: computational guarantees allow a negligible loss depending on the efficient prover (p. 44); s + negl and s denote the same predicate
--   - reading: instance quantifiers → instances with λ < |x| ≤ q(λ); reason: 'All of the above holds for λ < n = |x| ≤ q(λ)' (p. 44)
--   - reading: a − b ≥ 1/poly(λ, |x|) → a(n) − b(n) ≥ 1/poly(n); reason: a, b are functions of n; on λ < n the two are equivalent
--   - reading: 'applying Theorem 11 to a Marriott–Watrous amplified verifier yields' → existence of such a CVQC; reason: the construction is the proof
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 49 (PDF 52), Corollary 2

import Mathlib
import Definitions.hex_8a.hex_8b.Def_QCatCVQC_Amp_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Corollary 2 (Single-copy completeness for arbitrary valid witnesses)** (arXiv:2602.09282v2,
p. 49, PDF 52). Let `V_QMA` verify `L ∈ QMA_{a,b}` with `0 ≤ b < a ≤ 1` and `a − b ≥ 1/poly`. Assuming
post-quantum LWE with superpolynomial modulus-to-noise ratio, there is a single-copy CVQC with negligible
computational soundness error such that for every `x ∈ L_yes`,
`Pr[CVQC accepts | |w⟩] ≥ (a − b)/(2 − a − b) − negl(λ)` whenever `Pr[V_{QMA,x}(|w⟩) = 1] ≥ a`.
(Instances `λ < n ≤ q(λ)` as in Theorem 11.) -/
theorem corollary_2 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) (L : PromiseLang)
    (Vq : QMAVerifier G) (a b : ℕ → ℝ) (hdec : Vq.Decides L a b)
    (hab : ∀ n, 0 ≤ b n ∧ b n < a n ∧ a n ≤ 1) (hgap : InvPolyLB fun n => a n - b n)
    (q : Polynomial ℕ) :
    UnderLWE G (∃ Pc : Protocol G,
      (∀ l x, Pc.inLen l x = Vq.wlen x.length ∧ Pc.wOff l x = 0) ∧
      VerifierPPT Pc.V ∧ ProverStrict Pc ∧
      SoundNegl (G := G) Pc.V L (fun l n => l < n ∧ n ≤ q.eval l) (fun _ _ => 0) ∧
      ∃ ν : ℕ → ℝ, Negligible ν ∧ ∀ l x, x ∈ L.yes → l < x.length → x.length ≤ q.eval l →
        ∀ w : Bits (Vq.wlen x.length) → ℂ, IsUnitVec w → a x.length ≤ expect (Vq.M x) w →
          (a x.length - b x.length) / (2 - a x.length - b x.length) - ν l ≤
            accP Pc.V l x (Pc.P l x) (Pc.initJoint l x _ (R := Unit) fun p => w p.1)) := by sorry

end QCatCVQC
