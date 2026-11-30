-- Prove2me | Theorems.hex_af.hex_54.Thm_OnlineSteinitz_Reduction_router_history_facts
-- name    : OnlineSteinitz.Reduction.router_history_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:27.607943+00:00
-- url     : https://prove2.me/theorems/af5449b1-96b3-5602-84a1-eae1ea1fcce2
-- title:
--   Local visit records of Algorithm 1 are signer histories repaired by quota
-- statement:
--   Route any stream $xs$ through Algorithm 1 with signers $r_u$ and tapes $\omega_u$. Fix an internal node $u$ of capacity $m$ and let $h$ be its visit record (vector received, proposed sign, actual routing sign). Then
--
--   1. the proposed signs in $h$ are exactly what the persistent online signer $r_u$ with tape $\omega_u$ outputs on the stream of vectors received by $u$;
--   2. the actual routing signs are obtained from the proposals by the quota rule: a vector goes right if the left child is already full, left if the right child is full, and otherwise follows its proposal;
--   3. the stream received by $u$ is a subsequence of the input stream.
--
--   These facts say that each node runs its signer on the vectors reaching it and that routing only overrides proposals when a child is full, as described in Algorithm 1.
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, §2.1 Algorithm 1 (p.5)

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem router_history_facts {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (ω : Node T → Ω) (xs : List E) (u : Node T) (hu : u ∈ internalNodes T) :
    proposedHistory ((execute rules ω xs).localHistory u) =
        signHistory (rules u) (ω u) (((execute rules ω xs).localHistory u).map Visit.vector) ∧
      (execute rules ω xs).localHistory u =
        repair u.2.val (proposedHistory ((execute rules ω xs).localHistory u)) ∧
      (((execute rules ω xs).localHistory u).map Visit.vector).Sublist xs := by sorry

end OnlineSteinitz.Reduction
