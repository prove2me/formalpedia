-- Prove2me | Theorems.hex_6d.hex_46.Thm_MPCRO_circuits
-- name    : MPCRO.circuits
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:54:40.258736+00:00
-- url     : https://prove2.me/theorems/6d462299-10b0-58fc-9a18-7bf17f37088c
-- title:
--   Linear-size circuits for the lower-bound functions
-- statement:
--   **Circuits for the lower-bound functions.** Over every field $K$: if $2\le n\le 2^\ell$, some fan-in-2 arithmetic circuit with at most $100 n\ell$ gates computes `select` on the encoded inputs; and if $1\le t<n$ and $\ell\ge1$, some circuit with at most $100 t\ell$ gates computes `hmSelect`.
-- source:
--   Hoover, Persiano, Yeo, "On the (Quantum) Communication Complexity of Secure MPC from a Random Oracle", arXiv:2611.04052, Theorem 5.7 and 5.8 (circuit size of f_ℓ)

import Definitions.hex_0e.hex_2b.Def_MPCRO

namespace MPCRO

theorem circuits (K : Type) [Field K] :
    (∀ n ℓ : ℕ, 2 ≤ n → n ≤ 2 ^ ℓ →
      ∃ C : Circuit K, C.size ≤ 100 * n * ℓ ∧ C.Computes (selEnc n ℓ K) (select n ℓ K)) ∧
    (∀ n t ℓ : ℕ, 1 ≤ t → t + 1 ≤ n → 1 ≤ ℓ →
      ∃ C : Circuit K, C.size ≤ 100 * t * ℓ ∧ C.Computes (hmEnc t ℓ K) (hmSelect n t ℓ K)) := by
  sorry

end MPCRO
