-- Prove2me | Theorems.hex_d6.hex_86.Thm_KeychainProblem_matching_auction_algorithms
-- name    : KeychainProblem.matching_auction_algorithms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:56:57.207856+00:00
-- url     : https://prove2.me/theorems/d686df79-9321-5dea-8f6e-b8b6b42ff37a
-- title:
--   Polynomial-time oracles and allocation recovery for the antichain auction
-- statement:
--   The concrete auction constructed from a valid laminar matching instance has a polynomial-time explicit input constructor and a polynomial-time oracle for values, demand, and supporting prices. A polynomial-time map takes any allocation to a feasible matching $M$ satisfying
--   $$
--   w(M)=\sum_i v_i(S_i).
--   $$
--   The input constructor supplies an answer-length bound for the oracle. These maps implement the algorithmic part of the reduction from laminar matching to combinatorial auctions.
-- source:
--   Deo-Campo Vuong et al., arXiv:2509.06187v2, Section 3.2, Step 3 and Lemma 2, pp. 13–14; Appendix E.2, Algorithm 1 and its oracle applications, pp. 36–38.

import Definitions.hex_42.hex_a3.Def_KeychainProblem_MatchingAuction
open KeychainProblem KeychainProblem.MatchingAuction

theorem KeychainProblem.matching_auction_algorithms :
    ∃ (B : MWLMInst → ℕ) (Φ O Ψ : List Bool → List Bool),
      PolyTime Φ ∧ PolyTime O ∧ PolyTime Ψ ∧
      ∀ J : MWLMInst, J.Valid →
        Φ J.code.enc = (auction J (B J)).inputCode.enc ∧
        (auction J (B J)).ValidOracle (fun q => O (pairEnc J.code.enc q)) ∧
        ∀ a : Fin J.b → Option (Fin J.a),
          ∃ M, J.IsLaminarMatching M ∧
            Ψ (pairEnc J.code.enc (allocCode a).enc) = (edgeSetCode M).enc ∧
            (auction J (B J)).welfare a = J.weight M := by sorry
