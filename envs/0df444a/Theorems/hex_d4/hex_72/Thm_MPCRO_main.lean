-- Prove2me | Theorems.hex_d4.hex_72.Thm_MPCRO_main
-- name    : MPCRO.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:54:40.113855+00:00
-- url     : https://prove2.me/theorems/d4728a50-e9c8-5b63-99b4-5eabf12503e5
-- title:
--   Communication lower bounds for MPC from a random oracle
-- statement:
--   **Main theorem (Theorems 5.7 and 5.8 in circuit form).** There are constants $c>0$ and $C$ such that:
--
--   1. For $1\le t<n\le 2^\ell$ and every finite field $K$ of size $q$, the function `select` has a circuit $C_\ell$ with $|C_\ell|\le 100 n\ell$, and every protocol for it relative to a random oracle with $Q$ queries, self-delimiting messages, error $\varepsilon$ and privacy $\delta$ against $t$ corruptions and $C(Q+1)^2$-query adversaries, with $2\varepsilon+6\delta\le 2/5$, has an input with expected communication at least $c\, n\ell\,\log_2 q\cdot t/(n-t)$, hence $\Omega(|C_\ell|\log q\cdot t/(n-t))$.
--   2. For $1\le t$, $2t+2\le n$, $\ell\ge1$, `hmSelect` has a circuit of size at most $100t\ell$, and every such protocol has an input with expected communication at least $c\, t\ell\log_2 q$, hence $\Omega(|C|\log q)$.
-- source:
--   Hoover, Persiano, Yeo, "On the (Quantum) Communication Complexity of Secure MPC from a Random Oracle", arXiv:2611.04052, Theorems 5.7 and 5.8

import Definitions.hex_0e.hex_2b.Def_MPCRO

namespace MPCRO

theorem main : ∃ c : ℝ, 0 < c ∧ ∃ C : ℕ,
    (∀ (n t ℓ : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
      1 ≤ t → t + 1 ≤ n → n ≤ 2 ^ ℓ →
      ∃ circ : Circuit K, circ.Computes (selEnc n ℓ K) (select n ℓ K) ∧
        circ.size ≤ 100 * n * ℓ ∧
        ∀ (X : Type) [Fintype X] [DecidableEq X] (ℓO : ℕ)
          (P : Protocol n X ℓO (fun _ => SelIn n ℓ K) (fun _ => K)) (Q : ℕ) (ε δ : ℝ),
          P.QueryBound Q → P.SelfDelimiting → P.Correct (select n ℓ K) ε →
          P.CutPrivate (select n ℓ K) t δ (C * (Q + 1) ^ 2) → 2 * ε + 6 * δ ≤ 2 / 5 →
          ∃ x : Fin n → SelIn n ℓ K,
            c * n * ℓ * Real.logb 2 (Fintype.card K) * t / ((n : ℝ) - t) ≤ P.expCost x) ∧
    (∀ (n t ℓ : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
      1 ≤ t → 2 * t + 2 ≤ n → 1 ≤ ℓ →
      ∃ circ : Circuit K, circ.Computes (hmEnc t ℓ K) (hmSelect n t ℓ K) ∧
        circ.size ≤ 100 * t * ℓ ∧
        ∀ (X : Type) [Fintype X] [DecidableEq X] (ℓO : ℕ)
          (P : Protocol n X ℓO (fun _ => HMIn t ℓ K) (fun _ => K)) (Q : ℕ) (ε δ : ℝ),
          P.QueryBound Q → P.SelfDelimiting → P.Correct (hmSelect n t ℓ K) ε →
          P.CutPrivate (hmSelect n t ℓ K) t δ (C * (Q + 1) ^ 2) → 2 * ε + 6 * δ ≤ 2 / 5 →
          ∃ x : Fin n → HMIn t ℓ K,
            c * t * ℓ * Real.logb 2 (Fintype.card K) ≤ P.expCost x) := by
  sorry

end MPCRO
