-- Prove2me | Theorems.hex_bf.hex_50.Thm_KeychainProblem_proposition_2
-- name    : KeychainProblem.proposition_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:58:01.21095+00:00
-- url     : https://prove2.me/theorems/bf5020bb-f815-5611-b706-8909504fac6e
-- title:
--   Proposition 2 — (1 − 1/e)-approximation for the Philosopher Inequality (edge-weighted online bipartite matching)
-- statement:
--   The Philosopher Inequality for edge-weighted online bipartite matching (unit capacities) admits a $(1-1/e)$-approximation algorithm running in time polynomial in $n,m,|\mathrm{supp}(p)|$. Its output policy's expected reward over its coins is at least $(1-1/e)$ times the Bayes optimal online reward.
--
--   Differences from the source:
--   - reading: runs in time O(n, m, |supp(p)|) → runs in polynomial time (bit model, sizes in unary); reason: the argument list of O(·) is a typo for a polynomial: p. 15 'only polynomially-many realizable edge sets', Appendix G.1 'run polynomial in the support size of p'
--   - reading: a (1 − 1/e)-approximation algorithm → a polynomial-time randomized algorithm (|x|^k + k fair coins) whose output policy's expected reward over its coins is at least (1 − 1/e)·OPT; reason: the (1 − 1/e) guarantee comes from the XOS rounding of [20], which holds in expectation over the algorithm's randomness
--   - encoding: prior p ∈ Δ(R≥0^{n×m}) over finitely many weight matrices → the support listed as (rational nonnegative weight matrix, positive rational probability) pairs summing to 1; capacities in unary; reason: an algorithm's input is a finite string; the support is given explicitly (G.1: time polynomial in |supp(p)|)
--   - encoding: the algorithm outputs a (deterministic) online policy → the algorithm outputs a finite table of (information set, offline node or none) pairs, executed as in Protocol 3 (a node is chosen only while it has capacity); reason: the paper's representation of deterministic WOBM policies (Appendix G.2)
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Proposition 2, p. 15

import Mathlib
import Definitions.hex_09.hex_9d.Def_KeychainProblem_WOBM

namespace KeychainProblem

/-- **Proposition 2** (Online Bipartite Matching Approximation) (Deo-Campo Vuong, Kleinberg,
Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Proposition 2, p. 15). The
Philosopher Inequality for the Edge-Weighted Online Bipartite Matching problem admits a
`(1 − 1/e)`-approximation algorithm that runs in time polynomial in `n, m, |supp(p)|`: a
randomized algorithm whose output policy's expected reward (over its coins) is at least
`(1 − 1/e)` times the Bayes optimal online reward, on every instance with unit capacities.

**Formalization Note.** The printed "runs in time O(n, m, |supp(p)|)" is read as polynomial in
`n, m, |supp(p)|` (p. 15: "our results require that there are only polynomially-many realizable
edge sets"; Appendix G.1: "run polynomial in the support size of p"); bit-model polynomial time
in the instance code, sizes in unary. The guarantee is in expectation over fair coins. -/
theorem proposition_2 :
    ∃ (A : List Bool → List Bool) (k : ℕ),
      WOBMRandApproxAlgOn WOBMInst.UnitCap (1 - Real.exp (-1)) A k := by sorry

end KeychainProblem
