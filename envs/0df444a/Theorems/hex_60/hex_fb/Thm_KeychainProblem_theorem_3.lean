-- Prove2me | Theorems.hex_60.hex_fb.Thm_KeychainProblem_theorem_3
-- name    : KeychainProblem.theorem_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:55:45.795922+00:00
-- url     : https://prove2.me/theorems/60fbbfe3-2ff3-544f-95d0-fe92d7f3971a
-- title:
--   Theorem 3 — DFBP reduces in polynomial time to Keychain Order Selection with n = m and uniform prior
-- statement:
--   The Downwards-Facing Bipartite Permutation problem reduces in polynomial time to the subclass of Keychain Order Selection with equally many keys and keychains and a uniform prior. There is a polynomial-time many-one reduction from the YES instances of DFBP to the KOS instances of this subclass in which some policy earns at least $(N+1)/2$ ($N$ the number of keys).
--
--   Differences from the source:
--   - reading: reduces to a subclass of the Keychain Order Selection problem (an optimization problem) → many-one reduction to the decision language: does the instance (N keys, N nonempty keychains, uniform prior) admit a policy with reward ≥ (N + 1)/2; reason: the proof (p. 43) decides exactly this question, the optimum characterized by Observation 9 and Lemma 4
--   - encoding: balanced bipartite graph with edges L → R → n × n Boolean edge matrix (the UTMP form of Appendix F.1), coded with n in unary; reason: footnote 5 and Appendix F.1: the two forms are the same data
--   - encoding: polynomial-time reduction → the published CookPvsNP.PolyReducible over {0,1}; reason: standard Karp reduction
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Theorem 3, p. 17

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_26.hex_3e.Def_KeychainProblem_OrderSelection

namespace KeychainProblem

/-- **Theorem 3** (Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem,
arXiv:2509.06187v2, Theorem 3, p. 17; restated with proof on p. 43). The Downwards-Facing
Bipartite Permutation (DFBP) problem reduces in polynomial time to the subclass of the Keychain
Order Selection problem with an equal number of keys and keychains (`n = m`) and a uniform prior
over key correctness: there is a polynomial-time many-one reduction from the language of YES
instances of DFBP to the language of such KOS instances in which some policy earns at least
`(N + 1)/2`.

**Formalization Note.** The KOS problem of the subclass is taken in its decision form "does the
instance (`N` keys, `N` nonempty keychains, uniform prior) admit a policy of reward at least
`(N + 1)/2`", the optimum characterized by Observation 9 and Lemma 4 that the paper's reduction
decides. DFBP instances are balanced bipartite graphs given by their `n × n` edge matrix.
Reductions are the published `CookPvsNP.PolyReducible` (Turing-machine computable in
polynomial time, `x ∈ L₁ ↔ f(x) ∈ L₂` for all strings). -/
theorem theorem_3 : CookPvsNP.PolyReducible dfbpLang kosUniformLang := by sorry

end KeychainProblem
