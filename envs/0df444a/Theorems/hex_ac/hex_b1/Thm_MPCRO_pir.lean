-- Prove2me | Theorems.hex_ac.hex_b1.Thm_MPCRO_pir
-- name    : MPCRO.pir
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:54:40.293892+00:00
-- url     : https://prove2.me/theorems/acb1c33c-3990-5d92-9f8f-5b5eac01038c
-- title:
--   PIR with correlated randomness needs $\Omega(Nb)$ communication
-- statement:
--   **Single-server PIR with correlated randomness needs linear communication (Theorems 5.1 and 5.6).** There is a constant $C$ such that every two-party PIR with correlated randomness for $N$ entries of $b$ bits, relative to a random oracle, with at most $Q$ oracle queries, self-delimiting messages, error $\varepsilon$ and privacy $\delta$ against the server for $C(Q+1)^2$-query adversaries, where $2\varepsilon+4\delta\le 2/5$, satisfies for every index $i$
--   $$\mathbb E_{D,\,\omega}\big[\mathrm{cost}\big] \;\ge\; \frac{N b}{50},$$
--   where $D$ is a uniform database.
-- source:
--   Hoover, Persiano, Yeo, "On the (Quantum) Communication Complexity of Secure MPC from a Random Oracle", arXiv:2611.04052, Theorems 5.1 and 5.6

import Definitions.hex_0e.hex_2b.Def_MPCRO

namespace MPCRO

theorem pir : ∃ C : ℕ, ∀ (N b : ℕ) (X : Type) [Fintype X] [DecidableEq X] (ℓ : ℕ)
    (P : Protocol 2 X ℓ (PIR.In N (Fin (2 ^ b))) (PIR.Out (Fin (2 ^ b)))) (Q : ℕ) (ε δ : ℝ),
    P.QueryBound Q → P.SelfDelimiting → P.Correct (PIR.f N (Fin (2 ^ b))) ε →
    P.CutPrivateFor (PIR.f N (Fin (2 ^ b))) {0} δ (C * (Q + 1) ^ 2) →
    2 * ε + 4 * δ ≤ 2 / 5 →
    ∀ i : Fin N, (N * b : ℝ) / 50 ≤
      avg fun p : (Fin N → Fin (2 ^ b)) × P.Coins => (cost (P.trans (PIR.input p.1 i) p.2) : ℝ) := by
  sorry

end MPCRO
