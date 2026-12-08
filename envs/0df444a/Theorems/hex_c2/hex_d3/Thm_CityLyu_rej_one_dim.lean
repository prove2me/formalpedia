-- Prove2me | Theorems.hex_c2.hex_d3.Thm_CityLyu_rej_one_dim
-- name    : CityLyu.rej_one_dim
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:40.657997+00:00
-- url     : https://prove2.me/theorems/c2d3060f-e1a0-51e0-9c61-555289d9d887
-- title:
--   Rejection sampling with a uniform interval, one coordinate
-- statement:
--   Let $\beta\le B$ be natural numbers, $v\in\mathbb{Z}$ with $|v|\le\beta$, and $y$ uniform on $[-B,B]\cap\mathbb{Z}$. Then $\Pr[y+v=t]=\frac{1}{2B+1}$ for every integer $t$ with $|t|\le B-\beta$, and $\Pr[\,|y+v|\le B-\beta\,]=\frac{2(B-\beta)+1}{2B+1}$. Neither depends on $v$.
-- source:
--   cf. V. Lyubashevsky, Fiat–Shamir with Aborts: Applications to Lattice and Factoring-Based Signatures, ASIACRYPT 2009, https://doi.org/10.1007/978-3-642-10366-7_35 — the rejection step, one coordinate (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

open Finset

/-- One-dimensional rejection sampling with a uniform interval. Let `|v| ≤ β ≤ B` and let `y` be
uniform on `[-B, B] ∩ ℤ`. Then every `t` with `|t| ≤ B - β` is hit by `y + v` with probability
exactly `1/(2B+1)`, and `|y + v| ≤ B - β` holds with probability exactly `(2(B-β)+1)/(2B+1)`;
neither depends on `v`. -/
theorem CityLyu.rej_one_dim (B β : ℕ) (hβ : β ≤ B) (v : ℤ) (hv : |v| ≤ (β : ℤ)) :
    (∀ t : ℤ, |t| ≤ (B : ℤ) - β →
        CityLyu.prob (Finset.Icc (-(B : ℤ)) B) (fun y => y + v = t) = 1 / (2 * (B : ℚ) + 1)) ∧
      CityLyu.prob (Finset.Icc (-(B : ℤ)) B) (fun y => |y + v| ≤ (B : ℤ) - β)
        = CityLyu.accRate B β := by sorry
