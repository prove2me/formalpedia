-- Prove2me | Theorems.hex_99.hex_9c.Thm_RGGThreshold_rbf52_geo
-- name    : RGGThreshold.rbf52_geo
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:08.431813+00:00
-- url     : https://prove2.me/theorems/999ce164-4d01-510a-a764-91809f010c3a
-- title:
--   Residual length of a row of the revealed coordinate matrix
-- statement:
--   Let $t=(t_{il})$ be an $n\times n$ real array, and let $W$ be the associated coordinate matrix
--
--   $$W_{ik}=t_{ik}\prod_{l<k}\sqrt{1-t_{il}^2}\quad(k<i),\qquad W_{ii}=\prod_{l<i}\sqrt{1-t_{il}^2},\qquad W_{ik}=0\quad(k>i).$$
--
--   For $v\le i$ write $\langle\pi_v(w_i),\pi_v(w_i)\rangle=\sum_{k<v}W_{ik}^2$ for the squared length of the first $v$ coordinates of row $i$, and $r_i(v)=\prod_{l<v}\sqrt{1-t_{il}^2}$ for its residual length.
--
--   If $\sum_{k<v}W_{ik}^2<1$, then
--
--   $$r_i(v)>0\qquad\text{and}\qquad r_i(v)^2=1-\sum_{k<v}W_{ik}^2 .$$
--
--   So on the projection event $\Pi_v$, where the projected squared lengths are close to $v/d<1$, each row still has positive residual length and its first $v$ coordinates and its residual length satisfy Pythagoras. This is the geometric input to the one-step bound of Lemma 5.2(a).
--
--   **Formalization Note** No hypothesis $|t_{il}|\le 1$ is assumed; it follows from the strict inequality, because an entry with $t_{il}^2\ge1$ would already make the projected squared length at least $1$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §5, Setup (⋆), p.15–16 (Gram–Schmidt coordinates $W_{ik}=t_{ik}\prod_{l<k}\sqrt{1-t_{il}^2}$, residual length $r_i(v)$; used in the proof of Lemma 5.2(a))

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn

namespace RGGThreshold

theorem rbf52_geo {n : ℕ} (t : Fin n → Fin n → ℝ) (i : Fin n) (v : ℕ) (hv : v ≤ i.val)
    (hlt : ipUpTo v (tW t) i i < 1) :
    0 < rres t i v ∧ rres t i v ^ 2 = 1 - ipUpTo v (tW t) i i := by sorry

end RGGThreshold
