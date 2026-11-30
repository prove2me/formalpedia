-- Prove2me | Theorems.hex_74.hex_5f.Thm_ChenCapacityTerminals_Exact_Guide_eq1_unit_masses
-- name    : ChenCapacityTerminals.Exact.Guide.eq1_unit_masses
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:36:00.750601+00:00
-- url     : https://prove2.me/theorems/745f8695-727c-5feb-92cf-c51282fc57ca
-- title:
--   Eq. (1): every missed set has $f(X)\ge L|X|/(4d^2(3+\lceil\log_2 n\rceil))$
-- statement:
--   This is inequality (1) of the introduction ("A property of every missed cut"), obtained from (2) with unit masses $b\equiv1$ and separator threshold $t=d$, as stated after Theorem 2.1 ("For $b\equiv1$, $t=d$, this gives $|X|\le B_df(X)/L$ with $B_d=C_dd$").
--
--   Let $X$ be a missed set: it avoids $r$ and the terminals $P_d$. Suppose that:
--   - every component of $T[X]$ has at most $d$ vertices, so $|X|\le d\,N$ for the number $N$ of components;
--   - by Lemma 2.3 with $\tau=L/(4d)$ and $K\le\lfloor\log_2n\rfloor$, we have $N\le(1+K)f(X)/\tau$;
--   - $L>0$, $f(X)\ge0$ and $d\ge1$.
--
--   Then
--   $$f(X)\ \ge\ \frac{L}{4d^2\,(3+\lceil\log_2 n\rceil)}\,|X| ,$$
--   which is the bound $f(X)\ge\frac{L}{O(d^2\log n)}|X|$ of (1).
--
--   **Formalization Note.** $|X|$ is the real number `sizeX`. The component count enters only through the two hypotheses above.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1, 'A property of every missed cut', inequality (1); Theorem 2.1: 'For b ≡ 1, t = d, this gives |X| ≤ B_d f(X)/L with B_d = C_d d.'

import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Guide

theorem eq1_unit_masses (n d K : ℕ) (hd : 1 ≤ d) (hK : K ≤ Nat.log 2 n)
    (L fX sizeX Ncomp : ℝ) (hL : 0 < L) (hf : 0 ≤ fX)
    -- unit masses with separator threshold t = d: each component of T[X] has at most d vertices
    (hmass : sizeX ≤ d * Ncomp)
    -- Lemma 2.3 with τ = L/(4d)
    (hcount : Ncomp ≤ (1 + K) * fX / (L / (4 * d))) :
    -- Eq. (1): f(X) ≥ L |X| / (4 d² (3 + ⌈log₂ n⌉)), i.e. f(X) ≥ L / O(d² log n) · |X|
    L * sizeX / (4 * d ^ 2 * (3 + Nat.clog 2 n)) ≤ fX := by sorry

end ChenCapacityTerminals.Exact.Guide
