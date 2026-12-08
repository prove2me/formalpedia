-- Prove2me | Theorems.hex_58.hex_54.Thm_PerfCompQPS_theorem_3_1
-- name    : PerfCompQPS.theorem_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:29.357892+00:00
-- url     : https://prove2.me/theorems/58544439-3e66-527d-880b-0bd287d5126b
-- title:
--   Theorem 3.1 (endpoint-inward turn-halving): 4r messages → 2r messages, perfect completeness kept, soundness (1 + √s)/2
-- statement:
--   For every admissible gate set $G$ there is a polynomial-time transformation $T$ on codes which maps the code of an interactive verifier $V$ followed by the code of a terminal-state preparation circuit $C$ to the code of an interactive verifier $V'=f(V,C)$ such that, for every $r\ge1$ and every $V$ with $4r$ messages: $V'$ has $2r$ messages; and if the state prepared by $C$ is a state accepted with certainty by the final measurement of $V$, then
--   - (completeness) if some prover $P$ of $V$ ends, before the final measurement, in the pure state $C|\bar0\rangle_{\mathsf{MW}}\otimes|\chi_{\mathrm{final}}\rangle$ (so $V$ accepts it with certainty), then some prover is accepted by $V'$ with probability $1$;
--   - (soundness) for every $s$, if every prover is accepted by $V$ with probability at most $s$, then every prover is accepted by $V'$ with probability at most $g_{\mathrm{inward}}(s)=(1+\sqrt s)/2$.
--
--   Differences from the source:
--   - encoding: completeness/soundness of a proof system for a promise problem → the clauses for one verifier V (one input), quantified over every V; reason: the promise-problem form follows by applying the clause at every x ∈ I_yes ∪ I_no
--   - encoding: perfect completeness and an honest prover whose terminal state on (M, W) is an efficiently preparable pure state → a prover whose terminal state is C|0̄⟩ ⊗ |χ⟩ with |χ⟩ a unit vector; reason: perfect completeness of that prover follows from the hypothesis that C|0̄⟩ is accepted with certainty, so it is not repeated
--   - reading: given as input the circuit descriptions of V and of the preparation circuit → T applied to the concatenation of the self-delimiting codes of V and C; reason: both codes are self-delimiting, so the pair is recoverable
--   - reading: "any reasonable gateset" (p. 3) → every gate set G with IsAdmissibleGateSet G (H, X, CNOT exactly implementable; every gate's inverse and controlled version exactly implementable, with ancillas); reason: the paper does not define "reasonable"; these are the exact operations its constructions use (EPR pairs and projections, coherent copies, controlled V_j and V_j†); stated for every such G
--   - encoding: message and private registers whose sizes may change along the interaction (footnote 11); intermediate verifier measurements (Protocol 1, step 2.2) → one fixed-width register (M, W) padded with |0⟩ qubits; unitary verifier circuits and one final measurement of an output wire; reason: padding is the paper's own footnote 12, and deferring measurements to the end is standard; the classes and the acceptance probabilities are unchanged
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Theorem 3.1, p. 13

import Definitions.hex_81.hex_a8.Def_PerfCompQPS_Interactive
import Definitions.hex_df.hex_92.Def_PerfCompQPS_Constants

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PolyTimeComputable)

/-- Theorem 3.1 (p. 13), endpoint-inward turn-halving. A polynomial-time map `T` on codes takes the
code of a verifier `V` followed by the code of a terminal-state preparation circuit `C` to the code
of a verifier `f V C`. Whenever `V` has `4r` messages (`r ≥ 1`), `f V C` has `2r` messages; and if
the state prepared by `C` is accepted with certainty by the final measurement of `V`, then
(completeness) an honest prover of `V` whose terminal state is the pure state prepared by `C` on
`(M, W)`, tensored with a private state, yields a prover accepted by `f V C` with certainty, and
(soundness) if every prover is accepted by `V` with probability at most `s`, then every prover is
accepted by `f V C` with probability at most `g_inward(s) = (1 + √s)/2`. -/
theorem theorem_3_1 (G : GateSet) (hG : IsAdmissibleGateSet G) :
    ∃ (T : Str → Str)
      (f : (V : IPVerifier G) → PrepCircuit G (V.msgQubits + V.privQubits) → IPVerifier G),
      PolyTimeComputable T ∧
      (∀ V C, T (V.encode ++ C.encode) = (f V C).encode) ∧
      ∀ (r : ℕ), 1 ≤ r →
        ∀ (V : IPVerifier G) (C : PrepCircuit G (V.msgQubits + V.privQubits)),
          V.rounds = 2 * r →
          (f V C).rounds = r ∧
          (V.PrepAcceptedWithCertainty C →
            ((∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (pr : Prover V P) (χ : P → ℂ),
                ∑ q, ‖χ q‖ ^ 2 = 1 ∧ pr.terminalState = fun a => C.prepared a.1 * χ a.2) →
              (f V C).AcceptsWith 1) ∧
            ∀ s : ℝ, V.AcceptsAllAtMost s → (f V C).AcceptsAllAtMost (gInward s)) := by sorry

end PerfCompQPS
