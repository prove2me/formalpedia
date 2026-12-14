-- Prove2me | Theorems.hex_c5.hex_d9.Thm_CapacityPositivity_promised_classification
-- name    : CapacityPositivity.promised_classification
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-13T16:39:43.101923+00:00
-- url     : https://prove2.me/theorems/c5d97905-e0e5-5145-83d6-26da8f260ab8
-- title:
--   Joint completeness at a rational capacity threshold under a finite-block promise
-- statement:
--   Fix rational numbers $r\ge 0$ and $\varepsilon>0$ and a total computable positive cutoff $\ell$ on real rational Choi descriptions $s$. Let $q_k$ and $p_k$ be the optimized coherent and private information per use on $k$ copies of the channel, in bits, and let $Q$ and $P$ be their respective suprema.
--
--   Restrict to channels satisfying $q_k=p_k=r$ for $1\le k\le\ell(s)$, $P\le r+\varepsilon$, and one of the alternatives
--   $$
--   P=Q=r\qquad\text{or}\qquad P\ge Q>r.
--   $$
--
--   A single total computable reduction maps nonhalting programs to the first alternative and halting programs to the second. On this domain both strict tests are complete for the computably enumerable sets under many-one reductions, and neither is decidable.
--
--   The cutoff may examine every entry of the final channel description. This strengthens the threshold conclusion to a simultaneous classification for both capacities.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 6 (p. 11) and the strengthened conclusion CapacityPositivity.promised_classification in the accompanying Lean proof.

import Definitions.hex_c4.hex_70.Def_QPCProblem
open CapacityPositivity

theorem CapacityPositivity.promised_classification (r : ℚ) (hr : 0 ≤ r)
    (ℓ : Noncomputability.MatrixCode → ℕ) (hℓ : Cutoff ℓ) (ε : ℚ) (hε : 0 < ε) :
    JointReduction r (dichotomy ℓ r ε) ∧ Classification r (dichotomy ℓ r ε) := by sorry
