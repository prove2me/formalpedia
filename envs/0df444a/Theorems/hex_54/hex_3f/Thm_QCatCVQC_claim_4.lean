-- Prove2me | Theorems.hex_54.hex_3f.Thm_QCatCVQC_claim_4
-- name    : QCatCVQC.claim_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:39.168301+00:00
-- url     : https://prove2.me/theorems/543f1097-a8f7-56dd-bcab-10af5680025c
-- title:
--   Claim 4 — testable soundness and knowledge survive compilation
-- statement:
--   Let $(P',V')$ be the compilation of $(P,V)$ by Construction 3. If $(P,V)$ has $(\eta,s)$-testable soundness, then $(P',V')$ has $(\eta/2,\,s+\mathrm{negl}(\lambda))$-testable soundness for sufficiently large security parameters. If $(P,V)$ is a $(d,s,\delta)$-testable proof of quantum knowledge for the relation decided by $V_{\mathsf{QMA}}$, then $(P',V')$ is a $(d+1,\,s+\mathrm{negl}(\lambda),\,\delta-\mathrm{negl}(\lambda))$-testable proof of quantum knowledge for sufficiently large security parameters.
--
--   These are properties of the compiled verifier; its first coin is the base verifier's branch coin.
--
--   Differences from the source:
--   - reading: a dual-mode trapdoor family with state recovery and a witness-preserving argument for NP → F satisfies Definition 10; W R is a witness-preserving argument for every NP relation R with negligible preservation error and negligible soundness; reason: 'argument for NP' read as one argument for every NP language
--   - encoding: f_pp evaluated on the answer a_i → a_i padded with zeros to F's input length N(λ), assumed ≥ the base answer length; reason: X = {0,1}^N must contain the message; padding changes no message
--   - encoding: the base verifier's internal state st → st = the base coins r; reason: V_1 is a deterministic function of the coins, so the coins determine V_2(st, ·)
--   - encoding: QPT cheating provers, extractors and distinguishers (with quantum advice) → circuits over a fixed finite universal gate set G (containing I, X, CNOT, closed under adjoints); cheating provers are families of strategies indexed by (λ, x) of size polynomial in λ+|x|; reason: the standard non-uniform post-quantum model; for guarantees uniform over the allowed instances, indexing by x is equivalent to reading x
--   - generalization: hypothesis: (η, s)-testable soundness (Definition 7, every λ) → required only for sufficiently large λ (a threshold per prover); reason: weaker hypothesis; Definition 7 implies it, so the statement specializes to the source
--   - generalization: the relation decided by V_QMA → every relation R; reason: the reduction is relation-independent; R = V_QMA's relation is a special case
--   - encoding: η (Definition 7: efficiently computable, ≥ 1/poly) → hypotheses InvPolyLB2 η and 0 < η ≤ 1; reason: Definition 7's standing conditions on η made explicit
--   - reading: instance quantifiers → instances with |x| ≤ q(λ) for a fixed polynomial q; reason: the convention of Section 3.4 (p. 17)
--   - reading: Definition 10's randomness domain R → membership r ∈ R (positive mass) is decidable in polynomial time (a clause of IsDMTF); reason: Construction 2's PPT verifier checks r_i, r_j ∈ R (p. 30) and the relation of L_NDCVQC (6) is an NP relation only if R is recognizable; Construction 1's R = Z_q^n × C is decidable in polynomial time
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 40-42 (PDF 43-45), Claim 4

import Mathlib
import Definitions.hex_f1.hex_29.Def_QCatCVQC_Gentle_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Claim 4** (Section 6.2.2, proof of Theorem 10; arXiv:2602.09282v2, pp. 40–42, PDF 43–45).
Compiling `(P, V)` with Construction 3: if `(P, V)` has `(η, s)`-testable soundness, then `(P', V')`
has `(η/2, s + negl(λ))`-testable soundness for sufficiently large security parameters; if `(P, V)` is
a `(d, s, δ)`-testable proof of quantum knowledge for a relation, then `(P', V')` is a
`(d + 1, s + negl(λ), δ − negl(λ))`-testable proof of quantum knowledge for sufficiently large security
parameters. (Properties of the compiled verifier.) -/
theorem claim_4 (G : GateSet) (hG : QiOPoQ.Supplement.IsUniversal G) (L : PromiseLang) (Vq : QMAVerifier G) (a b : ℕ → ℝ)
    (hdec : Vq.Decides L a b) (q : Polynomial ℕ)
    (F : DMTF G) (W : NPRel → Protocol G)
    (Pb : Protocol G) (hVb : VerifierPPT Pb.V) (hNA : NonAdaptive Pb.V) (hPb : ProverStrict Pb)
    (hin : ∀ l x, Pb.inLen l x = Vq.wlen x.length ∧ Pb.wOff l x = 0)
    (hFN : ∀ l n, n ≤ q.eval l → (Pb.V.shape l n).alen ≤ F.N l)
    (hF : F.IsDMTF)
    (hW : ∀ R : NPRel, R.IsNP → ∃ μ₁ μ₂ : ℕ → ℝ, Negligible μ₁ ∧ IsWPA (W R) R μ₁ μ₂ (fun _ _ => 0)) :
    let Rnd := ndRel Pb.V F (fun l _ => l)
    let V' := c3Verifier Pb.V F (fun l _ => l) (W Rnd).V
    (∀ η s : ℕ → ℕ → ℝ, InvPolyLB2 η → (∀ l n, 0 < η l n ∧ η l n ≤ 1) →
      TestableSoundEv (G := G) Pb.V L (fun l n => n ≤ q.eval l) η s →
      TestableSoundNegl (G := G) V' L (fun l n => n ≤ q.eval l) (fun l n => η l n / 2) s) ∧
    (∀ (Rl : Relation) (d : ℕ) (s δ : ℕ → ℕ → ℝ),
      IsTAoK (G := G) Pb.V Rl L (fun l n => n ≤ q.eval l) d s δ →
      IsTAoKNegl (G := G) V' Rl L (fun l n => n ≤ q.eval l) (d + 1) s δ) := by sorry

end QCatCVQC
