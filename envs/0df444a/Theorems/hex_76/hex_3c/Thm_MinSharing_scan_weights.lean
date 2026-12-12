-- Prove2me | Theorems.hex_76.hex_3c.Thm_MinSharing_scan_weights
-- name    : MinSharing.scan_weights
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T01:24:55.077336+00:00
-- url     : https://prove2.me/theorems/763cc081-f7ad-5f96-9390-07cce6722df3
-- title:
--   A bounded-register scan for positive welfare weights on a candidate support
-- statement:
--   For each fixed $n\ge2$ there is a real-valued test on an $n$-agent candidate consisting of a valuation matrix $v$ and a graph $G$. Its output is positive exactly when
--   $$\exists w\in\mathbb R_{>0}^n,\quad
--      w_\ell v_{\ell j}\le w_i v_{ij}
--      \quad\text{for all }(i,j)\in G\text{ and all }\ell.$$
--   For any family of candidates readable at cost $T$ by bounded-register scans, the test is computable at the same cost scale.
--
--   This realizes the welfare-weight part of the fPO support filter. It makes no assumption about whether the proposed graph covers every object.
-- source:
--   Sandomirskiy and Segal-Halevi, Efficient Fair Division with Minimal Sharing, https://arxiv.org/pdf/1908.01669v3, Lemma 2.3, equation (2.1), p.9, and the fPO filtering step of Lemma 3.9, p.18. Auxiliary computational version for a fixed number of agents.

import Definitions.hex_fa.hex_43.Def_MinSharing_Candidate

set_option autoImplicit false

namespace MinSharing

theorem scan_weights : ∀ n : ℕ, 2 ≤ n → ∃ ok : Candidate n → ℝ,
    (∀ d, 0 < ok d ↔ d.weights) ∧
    ∀ {X L : Type} (S : Scan.Source X L) (T : X → ℕ) (D : X → Candidate n),
      Candidate.Readable S T D → Scan.Can S T (fun x => ok (D x)) := by sorry

end MinSharing
