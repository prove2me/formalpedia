-- Prove2me | Theorems.hex_cf.hex_4f.Thm_ChoresWMMS_threshold_function_regularity
-- name    : ChoresWMMS.threshold_function_regularity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:36:06.153409+00:00
-- url     : https://prove2.me/theorems/cf4f6dda-2b8e-5faf-98b9-5a330c6550a2
-- title:
--   Regularity of $F_q,N_q$: $N_q(t)\le qmw^*t$, eventual vanishing, $F_q(0^+)=P$
-- statement:
--   Boundary behaviour of the scale functions $F_q$ and $N_q$ in the multiscale dual-price argument.
--
--   Let $N$ be a finite set of agents with weights $w_i>0$, maximal weight $w^*=\max_i w_i$, and dual multipliers $\lambda_i\ge0$. Let $M$ be a finite set of $m$ chores with prices $p_h\ge0$ and total $P=\sum_h p_h$. Put
--   $$
--   \omega(t)=\max\{w_i:\lambda_i\le t\}\quad(\max\emptyset=0),\qquad D(z)=|\{h:p_h>z\}|,\qquad E(z)=\sum_h(p_h-z)^+,
--   $$
--   and, for a scale $q>0$,
--   $$
--   F_q(t)=E\big(q\,t\,\omega(t)\big),\qquad N_q(t)=q\,t\,\omega(t)\,D\big(q\,t\,\omega(t)\big)
--   $$
--   (eqs. (9) and (11)). Then:
--
--   1. $0\le N_q(t)\le q\,m\,w^*\,t$ for every $t>0$;
--   2. there is $T$ such that for all $t\ge T$: $\omega(t)=w^*$, $N_q(t)=0$ and $F_q(t)=0$;
--   3. $F_q(t)\to P$ as $t\downarrow0$.
--
--   These are the regularity facts stated after eq. (11). They justify that $J(q)=\int_0^\infty N_q(t)\,dt/t$ is finite and that the scale integrations in the proof of the multiscale fractional bound (Theorem 4.8) are well defined.
--
--   **Formalization Note** $w^*$ is given with $w_i\le w^*$ for all $i$ and $w^*$ attained; $\omega$, $F_q$ and $N_q$ are given by their defining equations as hypotheses. The limit is along the right neighbourhood filter `𝓝[>] 0`.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 4.1.4, after eq. (11), p. 8: 'Note that J(q) is finite and nonnegative ... near zero, N_q(t) ≤ q m w∗ t, and for sufficiently large t, ω(t) = w∗ and N_q(t) = 0 ... Also, F_q(t) → P as t ↓ 0, and F_q(t) = 0 eventually.'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset Filter Topology

theorem threshold_function_regularity {N M : Type} [Fintype N] [Fintype M] (w lam : N → ℝ) (hw : ∀ i, 0 < w i)
    (hlam : ∀ i, 0 ≤ lam i) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h) (q : ℝ) (hq : 0 < q)
    (wstar : ℝ) (hws : ∀ i, w i ≤ wstar) (hws' : ∃ i, w i = wstar)
    (ω : ℝ → ℝ)
    (hω : ∀ t, ω t = if h : (univ.filter fun i => lam i ≤ t).Nonempty then
      (univ.filter fun i => lam i ≤ t).sup' h w else 0)
    (F Nq : ℝ → ℝ)
    (hF : ∀ t, F t = ∑ h, max (p h - q * t * ω t) 0)
    (hN : ∀ t, Nq t = q * t * ω t * ((univ.filter (fun h => q * t * ω t < p h)).card : ℝ)) :
    (∀ t, 0 < t → 0 ≤ Nq t ∧ Nq t ≤ q * (Fintype.card M) * wstar * t) ∧
    (∃ T, ∀ t, T ≤ t → ω t = wstar ∧ Nq t = 0 ∧ F t = 0) ∧
    Tendsto F (𝓝[>] 0) (𝓝 (∑ h, p h)) := by sorry

end ChoresWMMS
