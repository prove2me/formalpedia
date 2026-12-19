-- Prove2me | Theorems.hex_ae.hex_30.Thm_ChoresWMMS_heavy_items_heavy_bins
-- name    : ChoresWMMS.heavy_items_heavy_bins
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:13:53.698107+00:00
-- url     : https://prove2.me/theorems/ae307079-2c91-5bb1-8363-04b9a938b14d
-- title:
--   Expensive chores occupy only bins with $w_j>\omega(t)$ (Lemma 4.7)
-- statement:
--   Expensive chores fit only into heavy bins (proof of Lemma 4.7, inequality (13)).
--
--   Let $M$ be a finite set of chores with nonnegative prices $p_h$, and let bins $j$ have weights $w_j$. Fix $u>0$, $\rho>1$, and thresholds $\omega_t\le\omega_u$ with $\omega_u>0$ (in the source, $\omega_t=\omega(t)$ and $\omega_u=\omega(u)$ for $u=st$, $s\ge1$). Let $\sigma$ assign each chore to a bin so that the capped sizes $z_h=\min\{p_h,\rho u\omega_u\}$ respect the capacities:
--   $$
--   \sum_{h:\ \sigma(h)=j} z_h\le u\,w_j\qquad\text{for every bin }j .
--   $$
--   Then
--   $$
--   \sum_{h:\ p_h>u\omega_t}\min\{p_h,\rho u\omega_u\}\ \le\ u\sum_{j:\ w_j>\omega_t} w_j .
--   $$
--
--   This is the packing step in the proof of Lemma 4.7. Every chore with $p_h>u\omega(t)$ has capped size larger than $u\omega(t)$, because $\rho u\omega(u)>u\omega(t)$, so it cannot be placed in a bin with $w_j\le\omega(t)$. Combined with $\sum_{j:w_j>\omega(t)}w_j\le R(t)$ from equation (10) and the capped-sum identity (8), this yields the pointwise inequality (13).
--
--   **Formalization Note** The packing is a function $\sigma$ from chores to bins, which is the integral packing provided by Lemma 4.6 (agent $a$'s row partition).
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 4.7, p. 9: 'Every item with p_h > uω(t) has capped size strictly greater than uω(t), because ρuω(u) > uω(t). Here ω(u) ≥ ω(t), s ≥ 1, and ρ > 1. Therefore these items occupy only bins with w_j > ω(t). Their total available capacity is at most uR(t) by Equation (10).'

import Mathlib

namespace ChoresWMMS

open Finset

theorem heavy_items_heavy_bins {H B : Type} [Fintype H] [Fintype B] [DecidableEq B]
    (σ : H → B) (p : H → ℝ) (w : B → ℝ) (u ρ ωt ωu : ℝ)
    (hu : 0 < u) (hρ : 1 < ρ) (hωu : 0 < ωu) (hωt : ωt ≤ ωu) (hp : ∀ h, 0 ≤ p h)
    (hpack : ∀ j, ∑ h ∈ univ.filter (fun h => σ h = j), min (p h) (ρ * u * ωu) ≤ u * w j) :
    ∑ h ∈ univ.filter (fun h => u * ωt < p h), min (p h) (ρ * u * ωu) ≤
      u * ∑ j ∈ univ.filter (fun j => ωt < w j), w j := by sorry

end ChoresWMMS
