-- Prove2me | Theorems.hex_59.hex_7e.Thm_QCatCVQC_claim_3
-- name    : QCatCVQC.claim_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:46.731999+00:00
-- url     : https://prove2.me/theorems/597e07b8-bffa-5653-aa1c-d015ab1cccc6
-- title:
--   Claim 3 — compiled completeness c − negl
-- statement:
--   If $(P,V)$ has completeness $c$ then its compilation $(P',V')$ by Construction 3 has completeness $c-\mathrm{negl}(\lambda)$: the verdict measurement outputs $b=1$ with probability at least $c$, and on that branch the state is supported on witnesses of $\mathcal L_{\mathsf{NDCVQC}}$, which the NP argument accepts.
--
--   Formally, one strict polynomial-time honest prover for Construction 3's verifier has, for every $c$ for which the base protocol is $c$-complete, completeness $c-\nu$ with $\nu$ negligible.
--
--   Differences from the source:
--   - reading: Construction 3 (its honest prover and verifier) → the verifier of Construction 3 exactly; existence of an efficient honest prover for it; reason: Construction 3's honest prover uses implementation subroutines (reversible circuits for PPT predicates, state preparations) fixed only up to approximation; the verifier, which carries soundness, is defined exactly
--   - reading: a dual-mode trapdoor family with state recovery and a witness-preserving argument for NP → F satisfies Definition 10; W R is a witness-preserving argument for every NP relation R with negligible preservation error and negligible soundness; reason: 'argument for NP' read as one argument for every NP language
--   - encoding: f_pp evaluated on the answer a_i → a_i padded with zeros to F's input length N(λ), assumed ≥ the base answer length; reason: X = {0,1}^N must contain the message; padding changes no message
--   - encoding: the base verifier's internal state st → st = the base coins r; reason: V_1 is a deterministic function of the coins, so the coins determine V_2(st, ·)
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - encoding: QPT honest algorithms → hypothesis IsUniversal G on the gate set; reason: efficient honest provers are built over a universal gate set
--   - reading: instance quantifiers → instances with |x| ≤ q(λ) for a fixed polynomial q; reason: the convention of Section 3.4 (p. 17)
--   - reading: Definition 10's randomness domain R → membership r ∈ R (positive mass) is decidable in polynomial time (a clause of IsDMTF); reason: Construction 2's PPT verifier checks r_i, r_j ∈ R (p. 30) and the relation of L_NDCVQC (6) is an NP relation only if R is recognizable; Construction 1's R = Z_q^n × C is decidable in polynomial time
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 40 (PDF 43), Claim 3

import Mathlib
import Definitions.hex_f1.hex_29.Def_QCatCVQC_Gentle_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Claim 3** (Section 6.2.2, proof of Theorem 10; arXiv:2602.09282v2, p. 40, PDF 43). Let
`(P, V)` be a CVQC and `(P', V')` the result of compiling it with Construction 3. If `(P, V)` has
completeness `c`, then `(P', V')` has completeness `c − negl(λ)`.

Formalized for the verifier of Construction 3 and one strict polynomial-time honest prover for it
(the same for every `c`). -/
theorem claim_3 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) (L : PromiseLang) (Vq : QMAVerifier G) (a b : ℕ → ℝ)
    (hdec : Vq.Decides L a b) (q : Polynomial ℕ)
    (F : DMTF G) (W : NPRel → Protocol G)
    (Pb : Protocol G) (hVb : VerifierPPT Pb.V) (hNA : NonAdaptive Pb.V) (hPb : ProverStrict Pb)
    (hin : ∀ l x, Pb.inLen l x = Vq.wlen x.length ∧ Pb.wOff l x = 0)
    (hFN : ∀ l n, n ≤ q.eval l → (Pb.V.shape l n).alen ≤ F.N l)
    (hF : F.IsDMTF)
    (hW : ∀ R : NPRel, R.IsNP → ∃ μ₁ μ₂ : ℕ → ℝ, Negligible μ₁ ∧ IsWPA (W R) R μ₁ μ₂ (fun _ _ => 0)) :
    let Rnd := ndRel Pb.V F (fun l _ => l)
    let V' := c3Verifier Pb.V F (fun l _ => l) (W Rnd).V
    ∃ P' : (l : ℕ) → (x : Str) → Strategy G (V'.sh l x),
      ProverStrict (compiledProtocol Pb V' P') ∧
      ∀ c : ℕ → ℕ → ℝ, Complete Pb Vq L a (fun l n => n ≤ q.eval l) c →
        ∃ ν : ℕ → ℝ, Negligible ν ∧
          Complete (compiledProtocol Pb V' P') Vq L a (fun l n => n ≤ q.eval l)
            (fun l n => c l n - ν l) := by sorry

end QCatCVQC
