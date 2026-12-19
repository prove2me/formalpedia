-- Prove2me | Theorems.hex_8b.hex_f4.Thm_ChoresWMMS_refined_window_bound
-- name    : ChoresWMMS.refined_window_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:47:25.162333+00:00
-- url     : https://prove2.me/theorems/8bf4c6a2-a598-5484-ae40-1c3ac1cdd42e
-- title:
--   Refined window bound: $sc^{h_2}-sc^{h_1-1}\le v_b([h_1,h_2])-\sum_{e\in S}v_{A(e)}(e)$
-- statement:
--   This is the refinement step that turns the first social-cost bound into the refined bound (1) in the proof of Claim 5 (Section 4.2, p. 11): "we can safely subtract $v_{r_{i'}}(e_j)-v_{r_i}(e_j)\ge v_{r_i}(e_j)$ from the upper bound and maintain the inequality."
--
--   Let $I$ be a canonical instance and consider any run of Algorithm 1. Let $1\le h_1\le h_2+1$, and suppose agent $b$ is active in the round of every item of the window $[h_1,h_2]$. Let $S$ be the set of items of the window that are allocated to an agent $a$ of strictly larger weight, $w_a>w_b$, and for $e\in S$ write $c(e)=v_a(e)$ for the cost paid by its receiver. Then
--
--   $$
--   sc^{h_2}(N)-sc^{h_1-1}(N)\;\le\;v_b([h_1,h_2])-\sum_{e\in S}c(e).
--   $$
--
--   Compared with the plain window estimate $sc^{h_2}(N)-sc^{h_1-1}(N)\le v_b([h_1,h_2])$, every item handed to a heavier agent while $b$ is still active can be charged twice: once in the social cost and once as a saving against $b$'s cost. In the proof of Lemma 1, $b$ is a delegating agent $a_{r_{i'}}$ and the heavier agents are those of $G_{r_i}\cup\dots\cup G_{r_{i+1}-1}$ that receive items after round $d_{r_{i+1}}$. Their accumulated costs are the quantities $Y_i$ subtracted in (1).
--
--   **Formalization Note** $sc^H(N)$ is `socialCost I own H univ`, the window is `itemInterval h₁ h₂` (1-based), and $c(e)$ is `(own e).elim 0 (fun a => I.v a e)`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, proof of Claim 5, p. 11: 'Due to the construction of the canonical instance, v_{r_i}(e_j) <= 1/2 v_{r_{i'}}(e_j). Therefore, we can safely subtract v_{r_{i'}}(e_j) - v_{r_i}(e_j) >= v_{r_i}(e_j) from the upper bound and maintain the inequality.' (leading to Eq. (1)).

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem refined_window_bound {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (b : Fin n) (h₁ h₂ : ℕ) (h1 : 1 ≤ h₁) (h12 : h₁ ≤ h₂ + 1)
    (hb : ∀ e ∈ itemInterval (m := m) h₁ h₂, b ∈ activeSet I own e) :
    socialCost I own h₂ univ - socialCost I own (h₁ - 1) univ ≤
      I.cost b (itemInterval h₁ h₂) -
        ∑ e ∈ (itemInterval (m := m) h₁ h₂).filter
            (fun e => ∃ a, own e = some a ∧ I.w b < I.w a),
          (own e).elim 0 (fun a => I.v a e) := by sorry

end ChoresWMMS
