-- Prove2me | Theorems.hex_88.hex_88.Thm_ChoresWMMS_ELB_geometric_capacity_profile
-- name    : ChoresWMMS.ELB.geometric_capacity_profile
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:11:05.811664+00:00
-- url     : https://prove2.me/theorems/88881e37-7549-52fa-9dfd-b46602583f37
-- title:
--   Profile of $f_\ell=tg^\ell/(\ell+3)$: minimum $q$ at $\ell=t-3,t-2$
-- statement:
--   The profile of the sequence $f_\ell=t g^\ell/(\ell+3)$ from the proof of the geometric capacity inequality (Lemma 5.3).
--
--   Let $t\ge4$ be an integer, $g=1+1/t$ and $q=g^{t-3}$. For integers $\ell\ge0$ put
--   $$
--   f_\ell=\frac{t\,g^{\ell}}{\ell+3}.
--   $$
--   Then:
--
--   1. $\dfrac{f_{\ell+1}}{f_\ell}=\dfrac{(t+1)(\ell+3)}{t(\ell+4)}$ for every $\ell\ge0$;
--   2. $f_{t-3}=q$;
--   3. $f_{t-2}=q$;
--   4. $f_{\ell+1}<f_\ell$ whenever $\ell+3<t$ (the sequence strictly decreases up to index $t-3$);
--   5. $f_\ell<f_{\ell+1}$ whenever $\ell+3>t$ (it strictly increases from index $t-2$ on).
--
--   Together these say that the minimum of $f$ is $f_{t-3}=f_{t-2}=q$, which is exactly the geometric capacity inequality $t g^\ell\ge q(\ell+3)$ (eq. (27)) used to show that the staged packings of Lemma 5.5 fit within the weights of the lower-bound instance $I_{t,K}$.
--
--   **Formalization Note** $g$ and $q$ are the definitions `ChoresWMMS.ELB.g` and `ChoresWMMS.ELB.q`; natural-number subtraction $t-3$, $t-2$ is exact since $t\ge4$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5.2, proof of Lemma 5.3, p. 12: 'Set f_ℓ = tg^ℓ/(ℓ + 3). Then f_{ℓ+1}/f_ℓ = (t + 1)(ℓ + 3)/(t(ℓ + 4)). The numerator minus the denominator is ℓ + 3 − t. The sequence decreases up to index t − 3, has equal values at t − 3 and t − 2, and then increases. Its minimum is f_{t−3} = g^{t−3} = q.'

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

open Finset

theorem geometric_capacity_profile (t : ℕ) (ht : 4 ≤ t) :
    (∀ ℓ : ℕ, (t * g t ^ (ℓ + 1) / ((ℓ + 1 : ℕ) + 3 : ℝ)) / (t * g t ^ ℓ / ((ℓ : ℝ) + 3)) =
        ((t : ℝ) + 1) * ((ℓ : ℝ) + 3) / ((t : ℝ) * ((ℓ : ℝ) + 4))) ∧
    t * g t ^ (t - 3) / (((t - 3 : ℕ) : ℝ) + 3) = q t ∧
    t * g t ^ (t - 2) / (((t - 2 : ℕ) : ℝ) + 3) = q t ∧
    (∀ ℓ : ℕ, ℓ + 3 < t →
        t * g t ^ (ℓ + 1) / ((ℓ + 1 : ℕ) + 3 : ℝ) < t * g t ^ ℓ / ((ℓ : ℝ) + 3)) ∧
    (∀ ℓ : ℕ, t < ℓ + 3 →
        t * g t ^ ℓ / ((ℓ : ℝ) + 3) < t * g t ^ (ℓ + 1) / ((ℓ + 1 : ℕ) + 3 : ℝ)) := by sorry

end ChoresWMMS.ELB
