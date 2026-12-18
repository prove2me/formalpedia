-- Prove2me | Theorems.hex_49.hex_f0.Thm_TuzaBelowEightThirds_Tuza_Counts_combine
-- name    : TuzaBelowEightThirds.Tuza.Counts.combine
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:38.399917+00:00
-- url     : https://prove2.me/theorems/49f0732f-d230-5f64-9b28-a61b538c06ed
-- title:
--   Exact 11-Slack Integer Dual Elimination ($1857\tau + 70\,\mathrm{extra} \le 4949k$)
-- statement:
--   Let `c : Counts` encode global integer parameters $(k, \tau, a, p, m, u, v, j)$ with derived quantities $\eta, V, B$, and let `z : Covers c` be a valid cover-accounting certificate with group parameters $(s, h, y, L, b, \mu, M_{24}, M_3, \lambda_{\mathrm{safe}}, \lambda_{\mathrm{root}}, u_{\mathrm{sa}}, v_T^{\mathrm{ex}})$ and scaled weights `boundary` and `contacts`. Suppose $\mathrm{extra}, f \in \mathbb{Z}$ satisfy the strengthened two-coloring inequality
--
--   $$8\tau + \mathrm{extra} \le 4(3k + 3a + p) + 8(p - s - h) + \mathrm{boundary} + \mathrm{contacts},$$
--
--   the simultaneous-switching bound $2(b + \lambda_{\mathrm{safe}}) \le V + v_T^{\mathrm{ex}} + j + 5B - 5\eta$, the exact-$u$ free-page packing upper bound $f \le u + 2j + 2B - 5\eta$, and the baseline free-page cover inequality $3(\tau + p) \le 9(a + m) + 6L + 8(f - L)$. Then
--
--   $$1857\,\tau + 70\,\mathrm{extra} \le 4949\,k.$$
--
--   This exact dual elimination closes the single-step linear system for Theorem 1.1: taking $\mathrm{extra} = 1$ (from the strict constant-coloring surplus on nonempty clusters) produces $1857\tau + 70 \le 4949k$ with zero rounding loss, establishing the ratio $4949/1857 = 8/3 - 1/619$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 7 (Proof of Theorem 1.1) / Tuza.lean

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza

open TuzaBelowEightThirds TuzaBelowEightThirds.Tuza TuzaBelowEightThirds.Tuza.Counts
variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]
variable (c : Counts)

theorem TuzaBelowEightThirds.Tuza.Counts.combine (z : Covers c) (extra : ℤ)
    (col_slack : 8*c.tau + extra ≤
      4*(3*c.k+3*c.a+c.p) + 8*(c.p-z.s-z.h) + z.boundary + z.contacts)
    (hs : 2*(z.b + z.lam_safe) ≤ c.V + z.v_T_ex + c.j + 5*c.B - 5*c.eta)
    (f : ℤ) (hf : f ≤ c.u + 2*c.j + 2*c.B - 5*c.eta)
    (res : 3*(c.tau+c.p) ≤ 9*(c.a+c.m) + 6*z.L + 8*(f-z.L)) :
    1857*c.tau + 70*extra ≤ 4949*c.k := by sorry
