-- Prove2me | Theorems.hex_53.hex_80.Thm_ChoresWMMS_tie_break_halving
-- name    : ChoresWMMS.tie_break_halving
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:41:16.66997+00:00
-- url     : https://prove2.me/theorems/538047da-698a-52bf-b28c-46a687126f23
-- title:
--   Tie-break in canonical instances: $v_a(e)\le\frac12 v_b(e)$ for a lighter active agent $b$
-- statement:
--   This is the inequality "due to the construction of the canonical instance, $v_{r_i}(e_j)\le\frac12 v_{r_{i'}}(e_j)$" used to derive the refined upper bound (1) in the proof of Lemma 1 (Section 4, p. 11).
--
--   Let $I$ be a canonical instance: weights and costs are powers of $\tfrac12$ times $w_1$, valuations are IDO, and $\mathrm{WMMS}_i=w_i$. Consider any run of Algorithm 1 on $I$. In the round of item $e$, the algorithm gives $e$ to an active agent with the smallest cost for $e$, breaking ties in favour of the smallest weight. Suppose $e$ is allocated to agent $a$, and agent $b$ is active in that round ($b\in N_h$) with a strictly smaller weight, $w_b<w_a$. Then
--
--   $$
--   v_a(e)<v_b(e)\qquad\text{and}\qquad v_a(e)\le\tfrac12\,v_b(e).
--   $$
--
--   In the proof of Lemma 1, $a$ is an agent of $G_{r_i}\cup\dots\cup G_{r_{i+1}-1}$ that receives an item after round $d_{r_{i+1}}$, and $b$ is a delegating agent $a_{r_{i'}}$ with $i'>i$, which is still in the algorithm. The inequality is what allows the difference $v_{r_{i'}}(e_j)-v_{r_i}(e_j)$ to be subtracted from the upper bound on the social cost.
--
--   **Formalization Note** A run of Algorithm 1 is any `own` satisfying `IsAlgorithm1Run`, with remaining ties broken arbitrarily. The set $N_h$ of the round of $e$ is `activeSet I own e`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4, proof of Lemma 1, p. 11: 'Then, in the above upper bound, the social cost increased by allocating e_j is estimated as v_{r_{i'}}(e_j) with i' > i while it should be v_{r_i}(e_j). Due to the construction of the canonical instance, v_{r_i}(e_j) <= 1/2 v_{r_{i'}}(e_j).' (Algorithm 1 tie-breaking, p. 9).

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem tie_break_halving {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (e : Fin m) (a b : Fin n) (ha : own e = some a) (hb : b ∈ activeSet I own e)
    (hw : I.w b < I.w a) :
    I.v a e < I.v b e ∧ 2 * I.v a e ≤ I.v b e := by sorry

end ChoresWMMS
