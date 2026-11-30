-- Prove2me | Theorems.hex_81.hex_55.Thm_OnlineSteinitz_Reduction_router_completion
-- name    : OnlineSteinitz.Reduction.router_completion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:50.43161+00:00
-- url     : https://prove2.me/theorems/815500a3-b735-4286-8bd9-440d4a2f7597
-- title:
--   Completed run of Algorithm 1: permutation, quotas and split errors
-- statement:
--   Let $T\ge 1$ and let $v_0,\dots,v_{T-1}$ be a complete input in a real vector space, routed by Algorithm 1 with arbitrary signers and tapes. Let $w_j$ denote the output vector at slot $j$. Then
--
--   1. there is a permutation $\pi$ of $\{0,\dots,T-1\}$ with $w_j=v_{\pi(j)}$ for every slot $j$, and arrival $\pi(j)$ is recorded at slot $j$;
--   2. every internal node $u$ of the position tree, with interval $I_u$ of capacity $m_u$, is visited exactly $m_u$ times, and exactly $m_{u_L}=\lceil m_u/2\rceil$ of these visits are routed to the left child;
--   3. the actual split error of the completed output at $u$,
--   $$\operatorname{err}_u=\operatorname{tot}_{u_L}-\frac{m_{u_L}}{m_u}\operatorname{tot}_u,$$
--   equals the error computed from the node's local visit record, namely the sum of the vectors it routed left minus $\frac{m_{u_L}}{m_u}$ times the sum of all vectors it received.
--
--   This records that quota repair delivers exactly the prescribed number of vectors to each child, which is used in the proof of Lemma 2.3 and Theorem 2.1.
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, Algorithm 1 (p.5), equation (2.5) (p.7) and proof of Lemma 2.3 (p.8)

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem router_completion {T : ℕ} (hT : 0 < T) {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (rules : Node T → Signer E Ω) (ω : Node T → Ω) (v : Fin T → E) :
    (∃ π : Equiv.Perm (Fin T), ∀ j : Fin T,
        output (execute rules ω (List.ofFn v)) j.val = v (π j) ∧
        ((execute rules ω (List.ofFn v)).placed[(π j).val]?).map Prod.fst = some j.val) ∧
      (∀ u ∈ internalNodes T,
        ((execute rules ω (List.ofFn v)).localHistory u).length = u.2.val ∧
        leftCount ((execute rules ω (List.ofFn v)).localHistory u) = leftSize u.2.val ∧
        splitError (output (execute rules ω (List.ofFn v))) u =
          localError u.2.val ((execute rules ω (List.ofFn v)).localHistory u)) := by sorry

end OnlineSteinitz.Reduction
