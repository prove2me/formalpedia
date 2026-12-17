-- Prove2me | Theorems.hex_87.hex_5e.Thm_KeychainProblem_proposition_1
-- name    : KeychainProblem.proposition_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:24.263516+00:00
-- url     : https://prove2.me/theorems/875e781a-7562-5379-a562-4587447f28d4
-- title:
--   Proposition 1 — known order, one correct key: reduction to maximum weight bipartite matching
-- statement:
--   Computing a Bayes optimal policy for the Keychain Problem with known keychain order and one correct key reduces to maximum weighted bipartite matching. There are polynomial-time maps $\Phi,\Psi$ such that, for every instance $\langle n,\{C_t\},p\rangle$:
--   - $\Phi$ outputs the bipartite graph with keys on the left and keychains on the right, an edge $(k,t)$ iff $k\in C_t$, of weight $r_{k,t}=p_k\sum_{\tau\ge t}\mathbf 1\{k\in C_\tau\}$ (each weight a sum of at most $m$ terms);
--   - the Bayes optimal reward equals the maximum matching weight;
--   - $\Psi$ sends every matching $M$ to the deterministic exploitative policy that first tests key $k$ on keychain $t$ iff $(k,t)\in M$. Its expected reward is exactly $w(M)$.
--
--   Differences from the source:
--   - reading: reduces in O(nm²) time → polynomial-time maps Φ, Ψ in the mission's bit model, Φ producing the explicit weights r_{k,t} = p_k Σ_{τ≥t} 1{k ∈ C_τ} (n·m weights, each a sum of at most m terms); reason: O(nm²) is a unit-cost count (Appendix D.2: each r_{k,t} costs O(m)); the mission has one (bit) model, in which the explicit weight formula exhibits the count
--   - reading: reduces to maximum weighted bipartite matching → instance map, solution back-map, equality of the Bayes optimum (over all policies) with the maximum matching weight, and reward of the policy of M equal to w(M); reason: the correspondence proved in Appendix D.2
--   - encoding: prior p ∈ Δ([n]) real → rational prior with n, m in unary; reason: algorithm inputs are finite strings
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Proposition 1, p. 8

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_12.hex_aa.Def_KeychainProblem_Policies
import Definitions.hex_2c.hex_da.Def_KeychainProblem_Basic

namespace KeychainProblem

/-- **Proposition 1** (Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem,
arXiv:2509.06187v2, Proposition 1, p. 8; proof in Appendix D.2, pp. 29–30). Computing the Bayes
optimal policy for the Keychain Problem with known keychain order and one correct key reduces to
maximum weighted bipartite matching: there are polynomial-time maps `Φ` (instances) and `Ψ`
(matchings back to policies) such that, for every instance `⟨n, {C_t}, p⟩`,
* `Φ` outputs the bipartite graph with the keys on the left, the keychains on the right, an edge
  `(k, t)` iff `k ∈ C_t`, of weight `r_{k,t} = p_k · Σ_{τ ≥ t} 1{k ∈ C_τ}` (each weight a sum of
  at most `m` terms, `n · m` weights: the paper's `O(nm²)` count);
* the Bayes optimal reward (over all policies) equals the maximum weight of a matching;
* every matching `M` is sent to the deterministic exploitative policy `π_M` (key `k` tested for
  the first time on keychain `t` iff `(k, t) ∈ M`), whose expected reward equals `w(M)`.

**Formalization Note.** Bit-model polynomial time (`PolyTime`) on codes with `n`, `m` in
unary and a rational prior; the paper's `O(nm²)` is a unit-cost count, which the explicit
weight formula of `BasicInstQ.toBip` exhibits. `π_M` is `firstTestPolicy` of the assignment
`t ↦ k` read off `M`. -/
theorem proposition_1 :
    ∃ Φ Ψ : List Bool → List Bool, PolyTime Φ ∧ PolyTime Ψ ∧
      ∀ I : BasicInstQ, I.Valid →
        Φ I.code.enc = I.toBip.code.enc ∧
        basicOPT I.chains I.prior = I.toBip.maxMatching ∧
        ∀ M : Finset (Fin I.n × Fin I.m), I.toBip.IsMatching M →
          ∃ π : Fin I.m → Option (Fin I.n),
            Ψ (pairEnc I.code.enc (edgeSetCode M).enc) = (assignCode π).enc ∧
              (∀ k t, π t = some k ↔ (k, t) ∈ M) ∧
              basicReward I.chains I.prior (firstTestPolicy π) = I.toBip.weight M := by sorry

end KeychainProblem
