-- Prove2me | Theorems.hex_ce.hex_b3.Thm_PermutationRootsConjTExt_legendre_general_r_valuation_cancellation
-- name    : PermutationRootsConjTExt.legendre_general_r_valuation_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:12:22.29573+00:00
-- url     : https://prove2.me/theorems/ceb38bcf-1e1f-53eb-bef2-ed31b68e7a26
-- title:
--   Legendre general r valuation cancellation: Theorem 3: Exact Legendre cancellation for arbitrary remainder `0 <= r < p^(v+1)`:
-- statement:
--   Theorem 3: Exact Legendre cancellation for arbitrary remainder `0 <= r < p^(v+1)`:
--       Writing `v_p((M * p^(v+1) + r)!) = M * geomSum p v + v_p(M!) + v_p(r!)` and
--       `v_p(T_k(c)) = v_p(c!) + (v_p(T_k(r)) - v_p(r!)) - ((v + 1) * M + v_p(M!))`,
--       both `v_p(M!)` and `v_p(r!)` cancel identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutationRootsConjTExt.legendre_general_r_valuation_cancellation` from `lean/PermutationRootsConjTExt.lean` (`ARR-2026-2P7XZS5ZK68S4RP1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Unconditional Resolution of Rivera Conjecture 1.4, General-Remainder Artin-Hasse p-adic Valuation Laws, Sharp Parity Splits, Complete {2,3,5,7}-Smooth ", AIRR.SCIENCE record ARR-2026-2P7XZS5ZK68S4RP1, https://airr.science/papers/ARR-2026-2P7XZS5ZK68S4RP1/ — lean/PermutationRootsConjTExt.lean#L72-L85

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem PermutationRootsConjTExt.legendre_general_r_valuation_cancellation (p v M vM vrf vTr : Nat) (hp : p ≥ 1) :
    (M * geomSum p v + vM + vrf + vTr) - (vrf + ((v + 1) * M + vM)) = vTr + M * valSlope p v := by sorry
