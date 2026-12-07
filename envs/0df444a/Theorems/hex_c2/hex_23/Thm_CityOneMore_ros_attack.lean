-- Prove2me | Theorems.hex_c2.hex_23.Thm_CityOneMore_ros_attack
-- name    : CityOneMore.ros_attack
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:21.10461+00:00
-- url     : https://prove2.me/theorems/c223a7da-6f39-5a07-8a4e-dfe75397c190
-- title:
--   The ROS problem is solvable with $2\ell+1$ queries once $2^\ell\ge p$
-- statement:
--   Let $p$ be an odd prime and $\ell$ with $p\le2^\ell$. For every function $h:\mathbb Z_p^\ell\to\mathbb Z_p$, the explicit oracle algorithm $\mathrm{rosAttack}_{p,\ell}$ of the definition file makes at most $2\ell+1$ queries to $h$ and outputs a solution of the ROS problem for $h$: pairwise distinct $\rho_0,\dots,\rho_\ell\in\mathbb Z_p^\ell$ and $c\in\mathbb Z_p^\ell$ with
--   $$h(\rho_i)=\sum_j\rho_{i,j}\,c_j\quad\text{for all }i.$$
-- source:
--   F. Benhamouda, T. Lepoint, J. Loss, M. Orrù, M. Raykova, On the (in)security of ROS, EUROCRYPT 2021, https://eprint.iacr.org/2020/945 (the polynomial-time attack on ROS for $\ell>\log p$; here deterministic). Theorem number not verified against the paper

import Mathlib
import Definitions.hex_cd.hex_93.Def_CityOneMore

namespace CityOneMore

/-- **The ROS attack (BLLOR21).** Let `p` be an odd prime and
`ℓ ≥ log₂ p`. For every function `h : (ZMod p)^ℓ → ZMod p`, the explicit oracle algorithm
`rosAttack p ℓ` outputs a solution of the ROS problem for `h` (with probability 1) after at
most `2ℓ + 1` queries to `h`. -/
theorem ros_attack (p ℓ : ℕ) [Fact p.Prime] (hp : 2 < p) (hℓ : p ≤ 2 ^ ℓ)
    (h : RVec p ℓ → ZMod p) :
    rosValid h ((rosAttack p ℓ).count h).1.1 ((rosAttack p ℓ).count h).1.2 ∧
      ((rosAttack p ℓ).count h).2 ≤ 2 * ℓ + 1 := by
  sorry
end CityOneMore
