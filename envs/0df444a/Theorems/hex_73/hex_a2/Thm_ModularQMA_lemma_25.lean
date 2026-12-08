-- Prove2me | Theorems.hex_73.hex_a2.Thm_ModularQMA_lemma_25
-- name    : ModularQMA.lemma_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:53.473059+00:00
-- url     : https://prove2.me/theorems/73a278c6-ca88-5bc8-8fdf-4cf473f5fb96
-- title:
--   Lemma 25: soundness of the §5.4 compiler (corrected: the soundness clause of Theorem 18; AoKs complete)
-- statement:
--   There is an absolute constant $C$ such that for every succinct collision-resistant commitment, every state-preserving AoK scheme and every family of chosen-input committed SFS protocols for the concatenated commitments, the compiler of §5.4 instantiated with them satisfies, for every input protocol in normal form, the soundness clause of Theorem 18: for every $\chi$, $\varepsilon=1/\mathrm{poly}(\lambda)$ and QPT adversary $\tilde A$ against the compiled verifier there is a QPT adversary $A$ against the original verifier such that every QPT distinguisher of the verifier's output has advantage $\le C\varepsilon+\mathrm{negl}(\lambda)$.
--
--   Differences from the source:
--   - correction: the compiler satisfies soundness according to Definition 19 → the compiler satisfies the soundness clause of Theorem 18; reason: Definition 19 is committed SFS; Lemma 25 is "the soundness of the compiler" and its proof (pp. 34–35) establishes Theorem 18's soundness clause
--   - generalization: the compiler built from the assumed primitives → every instantiation with any succinct collision-resistant commitment, any AoK scheme satisfying Definition 11 and any chosen-input committed SFS protocols for the concatenated commitments (Definition 19); reason: the paper's compiler is one instantiation
--   - correction: Definition 11 (state-preserving AoK) with succinctness and extraction only → Definition 11 also requires completeness: the honest prover with a valid witness is accepted with probability 1 − negl(λ); reason: an argument of knowledge is complete; as printed, a verifier that always rejects satisfies Definition 11 (counterexample), and the compiler (p. 34) needs honest AoK runs to accept
--   - reading: chosen-input committed SFS "with parameter O(ε²)" and commitment (c₁, …, c_i) → parameter ε², commitment Com(m₁) ‖ … ‖ Com(m_i) (footnote 5); reason: one admissible choice of the O(·)
--   - reading: soundness ≤ O(ε) → ≤ C·ε(λ) + negl(λ), C absolute; reason: asymptotic reading of O(ε)
--   - encoding: the verifier outputs ⊥ if some sub-protocol rejects → the verifier stops at the first rejection and outputs ⊥; reason: its output is the same
--   - encoding: ε = 1/poly(λ) given to the parties → ε(λ) = 1/q(λ) for a polynomial q ≥ 1; the parties receive k = q(λ) (in unary for machines); reason: same parameter regime
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Lemma 25, p. 34

import Mathlib
import Definitions.hex_77.hex_de.Def_ModularQMA_Compiler

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Lemma 25** (p. 34, soundness of the compiler). There is an absolute constant `C` such
that, assuming succinct collision-resistant commitments, state-preserving succinct AoKs and
chosen-input committed SFS, the compiler of §5.4 (instantiated with them) satisfies the soundness
clause of Theorem 18 for every input protocol: every QPT adversary against the compiled verifier
is simulated by a QPT adversary against the original verifier up to `C·ε + negl(λ)` on the
verifier's output. -/
theorem lemma_25 : ∃ C : ℝ, ∀ Com : Commitment, Com.IsSuccinctCR → ∀ Sch : AoKScheme,
    Sch.IsStatePreservingAoK → ∀ Sfs : List ℕ → SFSProtocol,
    (∀ ls : List ℕ, (Sfs ls).IsCommittedSFS (Com.vec ls) true) →
    ∀ Pr : InputProtocol,
      SoundProg Pr (fun lam k χ => compiledProg Com Sch Sfs (Pr.V lam χ) lam k) C := by sorry

end ModularQMA
