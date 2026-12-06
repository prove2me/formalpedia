-- Prove2me | Theorems.hex_7b.hex_2b.Thm_SpeyerVandermonde_det_eq_superFactorial
-- name    : SpeyerVandermonde.det_eq_superFactorial
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T02:08:19.309483+00:00
-- url     : https://prove2.me/theorems/7b2bad42-c947-53de-883e-073ab18a72f9
-- title:
--   The Vandermonde determinant with nodes $0,1,\dots,n$ is the superfactorial
-- statement:
--   For every $n\ge 0$,
--   $$
--   \det\big(j^{\,i}\big)_{0\le i,j\le n}=\prod_{k=0}^{n} k!\;=\;\mathrm{sf}(n),
--   $$
--   where $\mathrm{sf}(n)$ is the superfactorial (`Nat.superFactorial`) and $0^0=1$. For example $n=3$ gives $0!\,1!\,2!\,3!=12$.
--
--   This is the first step of the Vandermonde valuation example of **David Speyer** on the GRH Polymath Zulip ([link](https://rh-polymath.zulipchat.com/#narrow/channel/658554-Extensions-of-the-proof/topic/Formalizing.20Vandermonde-style.20arguments/near/643880535)): the determinant equals $\prod_{0\le a<b\le n}(b-a)$, which is the product of the factorials.
-- source:
--   David Speyer, GRH Polymath Zulip, channel 'Extensions of the proof', topic 'Formalizing Vandermonde-style arguments', message 643880535, example (1), Dec 2026. https://rh-polymath.zulipchat.com/#narrow/channel/658554-Extensions-of-the-proof/topic/Formalizing.20Vandermonde-style.20arguments/near/643880535

import Mathlib

theorem SpeyerVandermonde.det_eq_superFactorial (n : ℕ) :
    (Matrix.of fun i j : Fin (n + 1) => ((j : ℤ) ^ (i : ℕ))).det = (Nat.superFactorial n : ℤ) := by sorry
