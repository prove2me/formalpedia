-- Prove2me | Theorems.hex_a0.hex_f5.Thm_KeychainProblem_theorem_1
-- name    : KeychainProblem.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:03:57.890179+00:00
-- url     : https://prove2.me/theorems/a0f522b7-32b6-56f2-af2f-b7a065ce58c6
-- title:
--   Theorem 1 — approximation-preserving reductions: Keychain with scenarios → MWLM → XOS auctions
-- statement:
--   **(i)** There is a polynomial-time approximation-preserving reduction from computing a Bayes optimal policy of the Keychain Problem with probabilistic scenarios $\langle n,S,p\rangle$ to Maximum Weight Laminar Matching. Polynomial-time maps $\Phi,\Psi$ send every valid instance $I$ to a valid MWLM instance $J$ with $\mathrm{OPT}(J)=\mathrm{OPT}(I)$, where $\mathrm{OPT}(I)$ is the Bayes optimal reward over all policies. They send every laminar matching $M$ of $J$ to a policy of $I$ whose expected reward is at least $w(M)$.
--
--   **(ii)** There is a polynomial-time approximation-preserving reduction from MWLM to Combinatorial Auctions with normalized, monotone, XOS valuations. Polynomial-time maps $\Phi$, $\mathrm{orc}$, $\Psi$ send every valid MWLM instance $J$ to a valid auction $I$ such that:
--   - the oracle answers computed by $\mathrm{orc}$ from $J$ are valid value, demand and supporting-price answers;
--   - $\mathrm{OPT}(I)=\mathrm{OPT}(J)$;
--   - every allocation maps to a laminar matching of weight at least its welfare.
--
--   Hence every $(\alpha,\epsilon)$-approximation algorithm for the target problem converts in polynomial time into an $(\alpha,\epsilon)$-approximation algorithm for the source problem.
--
--   Differences from the source:
--   - reading: polynomial time / O(POLY(n, m, |S|)) time (no machine model in the paper) → bit-model polynomial time (published CookPvsNP.PolyTimeComputable) on prefix-free codes in which every size parameter is written in unary and numbers are rationals; reason: the paper never fixes a computational model; one model is fixed for the whole mission and in it polynomial in the code length is polynomial in the paper's parameters
--   - generalization: approximation-preserving: any (α, ϵ)-approximation algorithm for the latter can be converted in polynomial time to one for the former → explicit polynomial-time reduction maps Φ, Ψ (and orc) with equal optima and back maps that never decrease the value; reason: composition with the maps converts every (α, ϵ)-approximation algorithm, for all α, ϵ at once, so the Lean statement implies the printed property; the proofs of Lemmas 1 and 2 build exactly these maps
--   - reading: the auctioneer has access to value, demand and supporting price oracles (Definition 2) → an oracle algorithm is a polynomial-time next-message function on transcripts that halts within |x|^k + k rounds with transcripts of length ≤ |x|^k + k, on the explicit input x = (n, m, B) in unary, correct for every valid oracle (any maximizer / any supporting prices) whose answers have length ≤ B; valuations are rational-valued; reason: the paper leaves the oracle model implicit; B is the bit size of the valuations, which the bit model counts in the input size
--   - encoding: prior p ∈ Δ(S) with real probabilities → the support S listed with positive rational probabilities summing to 1; reason: an algorithm's input is a finite string; the support is given explicitly as in the paper
--   - encoding: the algorithm outputs a (deterministic exploitative) policy → the algorithm outputs a finite table of (information set, key or ⊥) pairs, executed by Protocol 2; its reward is that of the executed policy; reason: the paper's own representation of such policies (p. 11, Protocol 2); the reward is computed for the executed policy, so no admissibility is assumed
--   - reading: laminar matching: M restricted to every G(t) is a matching (Definition 3) → every right node has at most one M-edge and every left node at most one M-edge into each R(t); reason: the paper's restatement on p. 12 and Definition 19 with b ≡ 1; it agrees with Definition 3 at every right node with a nonempty type set (all right nodes of the paper's instances)
--   - encoding: an allocation is a partition S_1, …, S_n of the items → an allocation gives each item to at most one buyer (items may stay unallocated); reason: valuations are monotone, so no optimum changes; it keeps instances with no buyer meaningful
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Theorem 1, p. 10

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_81.hex_92.Def_KeychainProblem_Scenarios
import Definitions.hex_da.hex_b9.Def_KeychainProblem_Laminar
import Definitions.hex_3b.hex_d0.Def_KeychainProblem_Auctions

namespace KeychainProblem

/-- **Theorem 1** (Reductions from Keychain to MWLM, then to Auctions) (Deo-Campo Vuong,
Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Theorem 1, p. 10).

* There is a polynomial-time approximation-preserving reduction from computing the Bayes optimal
  policy for the Keychain Problem with probabilistic scenarios to Maximum Weight Laminar
  Matching: polynomial-time maps `Φ` (instances) and `Ψ` (solutions back) such that every valid
  instance `I` is sent to a valid MWLM instance `J` with the same optimum (`OPT(J)` equals the
  Bayes optimal reward of `I` over all policies), and every laminar matching `M` of `J` is sent
  to a policy of `I` whose (executed, Protocol 2) expected reward is at least `w(M)`.
* There is a polynomial-time approximation-preserving reduction from MWLM to Combinatorial
  Auctions with normalized, monotone, XOS valuations: polynomial-time maps `Φ` (the explicit
  part `(n, m, B)` of the auction), `orc` (answering the auction's value, demand and
  supporting-price queries from the MWLM instance) and `Ψ` (allocations back), such that every
  valid MWLM instance `J` is sent to a valid auction `I` whose oracle `q ↦ orc⟨J, q⟩` is valid,
  with `OPT(I) = OPT(J)`, and every allocation `a` is sent to a laminar matching of weight at
  least the welfare of `a`.

**Formalization Note.** Computational model of `Def_KeychainProblem_Complexity`: bit-model
polynomial time (`CookPvsNP.PolyTimeComputable`) on codes in which all size parameters are
unary, so polynomial in the code length is the paper's `O(POLY(n, m, |S|))`. The pairs
`(Φ, Ψ)` with equal optima and value-nondecreasing back maps imply the printed meaning of
"approximation-preserving": composing any `(α, ϵ)`-approximation algorithm for the latter
problem with `Φ` and `Ψ` (and, for auctions, answering its queries with `orc`) gives a
polynomial-time `(α, ϵ)`-approximation algorithm for the former, for every `α, ϵ` at once.
Laminar matchings are those of p. 12; auction allocations may leave items unallocated. -/
theorem theorem_1 :
    (∃ Φ Ψ : List Bool → List Bool, PolyTime Φ ∧ PolyTime Ψ ∧
      ∀ I : ScenInst, I.Valid →
        ∃ J : MWLMInst, J.Valid ∧ Φ I.code.enc = J.code.enc ∧ J.opt = scenOPT I ∧
          ∀ M : Finset (Fin J.a × Fin J.b), J.IsLaminarMatching M →
            ∃ L : List (List (Finset (Fin I.n)) × Option (Fin I.n)),
              Ψ (pairEnc I.code.enc (edgeSetCode M).enc) = (tableCode L).enc ∧
                J.weight M ≤ scenReward I (protocol2 (tablePolicy L))) ∧
    (∃ Φ orc Ψ : List Bool → List Bool, PolyTime Φ ∧ PolyTime orc ∧ PolyTime Ψ ∧
      ∀ J : MWLMInst, J.Valid →
        ∃ I : CAInst, I.Valid ∧ Φ J.code.enc = I.inputCode.enc ∧
          I.ValidOracle (fun q => orc (pairEnc J.code.enc q)) ∧ I.opt = J.opt ∧
          ∀ a : Fin I.m → Option (Fin I.n),
            ∃ M : Finset (Fin J.a × Fin J.b), J.IsLaminarMatching M ∧
              Ψ (pairEnc J.code.enc (allocCode a).enc) = (edgeSetCode M).enc ∧
                I.welfare a ≤ J.weight M) := by sorry

end KeychainProblem
