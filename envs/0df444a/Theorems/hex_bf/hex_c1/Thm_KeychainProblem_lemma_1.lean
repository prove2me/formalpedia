-- Prove2me | Theorems.hex_bf.hex_c1.Thm_KeychainProblem_lemma_1
-- name    : KeychainProblem.lemma_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:00:23.536745+00:00
-- url     : https://prove2.me/theorems/bfc10a1c-8da8-5a9b-a24d-cdcd1818e7c8
-- title:
--   Lemma 1 — a polynomial-time (α, ϵ)-approximation for MWLM gives one for Probabilistic Scenarios
-- statement:
--   For any $\alpha\in(0,1]$ and $\epsilon\ge0$: if there is a polynomial-time $(\alpha,\epsilon)$-approximation algorithm for Maximum Weight Laminar Matching, then there is a polynomial-time $(\alpha,\epsilon)$-approximation algorithm for the Probabilistic Scenarios problem. The latter's $\mathrm{OPT}$ is the Bayes optimum over all policies.
--
--   Differences from the source:
--   - reading: polynomial time / O(POLY(n, m, |S|)) time (no machine model in the paper) → bit-model polynomial time (published CookPvsNP.PolyTimeComputable) on prefix-free codes in which every size parameter is written in unary and numbers are rationals; reason: the paper never fixes a computational model; one model is fixed for the whole mission and in it polynomial in the code length is polynomial in the paper's parameters
--   - encoding: prior p ∈ Δ(S) with real probabilities → the support S listed with positive rational probabilities summing to 1; reason: an algorithm's input is a finite string; the support is given explicitly as in the paper
--   - encoding: the algorithm outputs a (deterministic exploitative) policy → the algorithm outputs a finite table of (information set, key or ⊥) pairs, executed by Protocol 2; its reward is that of the executed policy; reason: the paper's own representation of such policies (p. 11, Protocol 2); the reward is computed for the executed policy, so no admissibility is assumed
--   - reading: laminar matching: M restricted to every G(t) is a matching (Definition 3) → every right node has at most one M-edge and every left node at most one M-edge into each R(t); reason: the paper's restatement on p. 12 and Definition 19 with b ≡ 1; it agrees with Definition 3 at every right node with a nonempty type set (all right nodes of the paper's instances)
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Lemma 1, p. 12

import Mathlib
import Definitions.hex_81.hex_92.Def_KeychainProblem_Scenarios
import Definitions.hex_da.hex_b9.Def_KeychainProblem_Laminar

namespace KeychainProblem

/-- **Lemma 1** (Reduction to Maximum Weight Laminar Matching) (Deo-Campo Vuong, Kleinberg,
Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Lemma 1, p. 12). For any
`α ∈ (0, 1]` and `ϵ ≥ 0`, if there is a polynomial time `(α, ϵ)`-approximation algorithm for the
Maximum Weight Laminar Matching problem then there is a polynomial time `(α, ϵ)`-approximation
algorithm for the Probabilistic Scenarios problem.

**Formalization Note.** `MWLMApproxAlg` and `ScenApproxAlg`: deterministic bit-model
polynomial-time algorithms on codes (sizes in unary); `OPT` of the scenarios problem is the
Bayes optimum over all policies and the output policy is executed by Protocol 2. -/
theorem lemma_1 (α ϵ : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hϵ : 0 ≤ ϵ)
    (h : ∃ A : List Bool → List Bool, MWLMApproxAlg α ϵ A) :
    ∃ A : List Bool → List Bool, ScenApproxAlg α ϵ A := by sorry

end KeychainProblem
