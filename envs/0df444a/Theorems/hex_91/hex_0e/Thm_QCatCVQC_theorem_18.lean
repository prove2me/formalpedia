-- Prove2me | Theorems.hex_91.hex_0e.Thm_QCatCVQC_theorem_18
-- name    : QCatCVQC.theorem_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:00.332403+00:00
-- url     : https://prove2.me/theorems/910e79af-3eb8-5ebb-901b-fcbff37ec5c9
-- title:
--   Theorem 18 — one-copy amplification, generic compiler
-- statement:
--   Let $\mathcal L\in\mathsf{QMA}_{a,b}$ with verifier $V_{\mathsf{QMA}}$ and $(P,V)$ a non-adaptive CVQC with strict polynomial-time provers, completeness $c$ and soundness $s$ (or $(\eta,s)$-testable soundness), $c-s\ge1/\mathrm{poly}(\lambda)$. There is a CVQC $(P',V')$ for $\mathcal L$ with:
--
--   * **amplified completeness**: $\Pr[(P'(|w\rangle),V')(1^\lambda,x)=1]\ge1-\mathrm{negl}(\lambda)$ for every $|w\rangle\in ES_{\ge a+p}(V_{\mathsf{QMA}})$, $p\ge1/\mathrm{poly}(\lambda)$;
--   * **amplified soundness**: negligible soundness error under post-quantum LWE;
--   * **complexity**: rounds and communication strictly polynomial, prover expected time $\mathrm{poly}(\lambda,|x|,1/p)$;
--   * **argument of knowledge**: if the base protocol satisfies Definition 8 for $\mathcal R$ with fixed inverse-polynomial extraction bound and gap, $(P',V')$ is an $\eta$-argument of knowledge for $\mathcal R$ with $\eta=1/p(\lambda)$.
--
--   Differences from the source:
--   - reading: post-quantum LWE with superpolynomial modulus-to-noise ratio → UnderLWE: for every sufficiently large c₀, decisional LWE with n = κ², m = ⌈c₀ n log₂ q⌉, σ = n is hard for every choice of primes 2^{8κ} ≤ q < 2^{8κ+1}; reason: the assumption of Section 4.1 (p. 26), which is the one the paper invokes
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - encoding: QPT honest algorithms → hypothesis IsUniversal G on the gate set; reason: efficient honest provers are built over a universal gate set
--   - reading: instance quantifiers → instances with |x| ≤ q(λ) for a fixed polynomial q; reason: the convention of Section 3.4 (p. 17)
--   - reading: computational soundness s (soundness error negl(λ)) → acceptance at most s + ν_{P*}(λ) with ν negligible for each QPT prover; reason: computational guarantees allow a negligible loss depending on the efficient prover (p. 44); s + negl and s denote the same predicate
--   - generalization: hypothesis: (η, s)-testable soundness (Definition 7, every λ) → required only for sufficiently large λ (a threshold per prover); reason: weaker hypothesis; Definition 7 implies it, so the statement specializes to the source
--   - reading: there exists a generic compiler → for every base protocol satisfying the hypotheses there is a compiled protocol; reason: the formal statement does not model compilers as efficient transformations
--   - reading: c − s = 1/poly(λ); p = 1/poly(λ) → c − s ≥ 1/poly(λ, |x|); p(λ) ≥ 1/poly(λ); reason: inverse-polynomial lower bounds
--   - reading: = 1 − negl(λ) → ≥ 1 − negl(λ); reason: a probability bound
--   - encoding: η = 1/p(λ) → η = 1/(p(λ) + 1); reason: avoids division by zero; same class
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 75 (PDF 78), Theorem 18; pp. 84-86, proof

import Mathlib
import Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs
import Definitions.hex_7a.hex_14.Def_QCatCVQC_DMTF_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Theorem 18 (1-Copy Amplification, Generic Compiler)** (arXiv:2602.09282v2, p. 75, PDF 78). Let
`L ∈ QMA_{a,b}` with verifier `V_QMA` and `(P, V)` any non-adaptive CVQC w.r.t. `V_QMA` with strict
polynomial-time provers, completeness `c` and soundness error `s` (or `(η, s)`-testable soundness),
`c − s ≥ 1/poly(λ)`. Then there is a CVQC `(P', V')` for `L` with:
* amplified completeness: `Pr[(P'(|w⟩), V')(1^λ, x) = 1] = 1 − negl(λ)` for every
  `|w⟩ ∈ ES_{≥a+p}(V_QMA)`, `p ≥ 1/poly(λ)`;
* amplified computational soundness: `negl(λ)` soundness error, assuming post-quantum LWE with
  superpolynomial modulus-to-noise ratio;
* complexity: rounds and communication strict `poly(λ, |x|)`; the prover's computation expected
  `poly(λ, |x|, 1/p)`;
* `η`-argument of knowledge: if the base protocol satisfies Definition 8 for `R` with fixed
  inverse-polynomial extraction bound and gap, `(P', V')` is an `η`-argument of knowledge for `R`
  (Definition 6), `η = 1/p(λ)`.
Instances `|x| ≤ q(λ)`. -/
theorem theorem_18 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) (L : PromiseLang)
    (Vq : QMAVerifier G) (a b : ℕ → ℝ) (hdec : Vq.Decides L a b) (q : Polynomial ℕ)
    (Pb : Protocol G) (hVb : VerifierPPT Pb.V) (hNA : NonAdaptive Pb.V) (hPb : ProverStrict Pb)
    (hinb : ∀ l x, Pb.inLen l x = Vq.wlen x.length ∧ Pb.wOff l x = 0)
    (c s : ℕ → ℕ → ℝ) (hgap : InvPolyLB2 fun l n => c l n - s l n)
    (hcomp : Complete Pb Vq L a (fun l n => n ≤ q.eval l) c)
    (hsound : SoundNegl (G := G) Pb.V L (fun l n => n ≤ q.eval l) s ∨
      ∃ η : ℕ → ℕ → ℝ, InvPolyLB2 η ∧ (∀ l n, 0 < η l n ∧ η l n ≤ 1) ∧
        TestableSoundEv (G := G) Pb.V L (fun l n => n ≤ q.eval l) η s) :
    UnderLWE G (∃ Pc' : Protocol G,
      (∀ l x, Pc'.inLen l x = Vq.wlen x.length ∧ Pc'.wOff l x = 0) ∧
      -- amplified completeness
      (∀ p : ℕ → ℝ, InvPolyLB p → ∃ μ : ℕ → ℝ, Negligible μ ∧
        ∀ l x, x ∈ L.yes → x.length ≤ q.eval l → ∀ w : Bits (Vq.wlen x.length) → ℂ, IsUnitVec w →
          w ∈ ESge (Vq.M x) (a x.length + p l) →
          1 - μ l ≤ accP Pc'.V l x (Pc'.P l x) (Pc'.initJoint l x _ (R := Unit) fun p => w p.1)) ∧
      -- amplified computational soundness
      SoundNegl (G := G) Pc'.V L (fun l n => n ≤ q.eval l) (fun _ _ => 0) ∧
      -- complexity
      VerifierPPT Pc'.V ∧ ProverUniform Pc' ∧
      (∃ P : Polynomial ℕ, ∀ p : ℕ → ℝ, InvPolyLB p → ∀ l x, x ∈ L.yes → x.length ≤ q.eval l →
        ∀ w : Bits (Vq.wlen x.length) → ℂ, IsUnitVec w → w ∈ ESge (Vq.M x) (a x.length + p l) →
          expCost Pc'.V l x (Pc'.P l x) (Pc'.initJoint l x _ (R := Unit) fun p => w p.1) ≤
            ((P.eval (l + x.length + ⌈1 / p l⌉₊) : ℕ) : ℝ)) ∧
      -- `η`-argument of knowledge
      (∀ (Rl : Relation) (d : ℕ) (δ₀ : ℕ → ℕ → ℝ),
        IsTAoK (G := G) Pb.V Rl L (fun l n => n ≤ q.eval l) d s δ₀ → InvPolyLB2 δ₀ →
        ∃ pp : Polynomial ℕ, IsAoK (G := G) Pc'.V Rl (fun l n => n ≤ q.eval l)
          (fun l _ => 1 / (((pp.eval l : ℕ) : ℝ) + 1)))) := by sorry

end QCatCVQC
