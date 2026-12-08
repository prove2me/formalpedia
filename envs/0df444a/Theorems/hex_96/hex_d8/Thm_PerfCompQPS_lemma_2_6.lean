-- Prove2me | Theorems.hex_96.hex_d8.Thm_PerfCompQPS_lemma_2_6
-- name    : PerfCompQPS.lemma_2_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:36:24.812487+00:00
-- url     : https://prove2.me/theorems/96d8308e-845a-53ec-a2f9-c50ae9e1be81
-- title:
--   Lemma 2.6 (EPR-pair completion): completeness exactly 1/2, soundness s < 1/2 → m + 2 messages, perfect completeness, soundness 1/2 + √(s(1 − s))
-- statement:
--   For every admissible gate set $G$ there is a transformation $V\mapsto V'$ of interactive verifiers, computed by a polynomial-time map on codes, such that for every verifier $V$ with $m=2\ell$ messages: $V'$ has $m+2$ messages; if some prover is accepted by $V$ with probability exactly $1/2$, then some prover is accepted by $V'$ with probability $1$; and for every $s<1/2$, if every prover is accepted by $V$ with probability $\le s$, then every prover is accepted by $V'$ with probability $\le g_{\mathrm{EPR}}(s)=\tfrac12+\sqrt{s(1-s)}$.
--
--   Differences from the source:
--   - reading: completeness exactly 1/2 → some prover is accepted by V with probability exactly 1/2; reason: the proof uses one prover whose decision qubit is I/2 (p. 12)
--   - reading: an explicit transformation of proof systems → a polynomial-time computable map on verifier codes (T (code V) = code (f V)), uniform in V; reason: "explicit" is what Theorem 1.1 applies to the polynomial-time generated verifiers V_x; a map chosen separately for each instance would make the lemma trivial
--   - encoding: completeness/soundness of a proof system for a promise problem → the clauses for one verifier V (one input), quantified over every V; reason: the promise-problem form follows by applying the clause at every x ∈ I_yes ∪ I_no
--   - reading: "any reasonable gateset" (p. 3) → every gate set G with IsAdmissibleGateSet G (H, X, CNOT exactly implementable; every gate's inverse and controlled version exactly implementable, with ancillas); reason: the paper does not define "reasonable"; these are the exact operations its constructions use (EPR pairs and projections, coherent copies, controlled V_j and V_j†); stated for every such G
--   - encoding: message and private registers whose sizes may change along the interaction (footnote 11); intermediate verifier measurements (Protocol 1, step 2.2) → one fixed-width register (M, W) padded with |0⟩ qubits; unitary verifier circuits and one final measurement of an output wire; reason: padding is the paper's own footnote 12, and deferring measurements to the end is standard; the classes and the acceptance probabilities are unchanged
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Lemma 2.6, p. 11

import Definitions.hex_81.hex_a8.Def_PerfCompQPS_Interactive
import Definitions.hex_df.hex_92.Def_PerfCompQPS_Constants

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PolyTimeComputable)

/-- Lemma 2.6 (p. 11), EPR-pair completion. A polynomial-time map on codes takes every verifier `V`
with `m = 2ℓ` messages to a verifier `f V` with `m + 2` messages such that, on every input, a prover
accepted by `V` with probability exactly `1/2` gives a prover accepted by `f V` with certainty, and
soundness `s < 1/2` of `V` gives soundness `g_EPR(s) = 1/2 + √(s(1 − s))` of `f V`. -/
theorem lemma_2_6 (G : GateSet) (hG : IsAdmissibleGateSet G) :
    ∃ (T : Str → Str) (f : IPVerifier G → IPVerifier G),
      PolyTimeComputable T ∧ (∀ V, T V.encode = (f V).encode) ∧
      ∀ V : IPVerifier G,
        (f V).rounds = V.rounds + 1 ∧
        (V.AcceptsExactly (1 / 2) → (f V).AcceptsWith 1) ∧
        ∀ s : ℝ, s < 1 / 2 → V.AcceptsAllAtMost s → (f V).AcceptsAllAtMost (gEPR s) := by sorry

end PerfCompQPS
