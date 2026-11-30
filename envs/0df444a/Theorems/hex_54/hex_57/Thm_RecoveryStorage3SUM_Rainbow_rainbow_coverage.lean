-- Prove2me | Theorems.hex_54.hex_57.Thm_RecoveryStorage3SUM_Rainbow_rainbow_coverage
-- name    : RecoveryStorage3SUM.Rainbow.rainbow_coverage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:35:00.746907+00:00
-- url     : https://prove2.me/theorems/545783b0-227b-5992-8baf-2519b8cb1169
-- title:
--   One rainbow table finds a fixed value with probability $\ge mt/(8P)$
-- statement:
--   Let $P$ be a prime, $g$ a map of $[P]$ into itself, $y$ a value with at least one preimage in $[P]$, and let $Q_2=|\{(u,v)\in[P]^2: g(u)=g(v)\}|$ be the collision count of $g$. Draw one rainbow table uniformly: $m$ start points in $[P]$ and $t$ affine column hashes $(a_j,b_j)\in[P]^2$. If
--
--   $$mt\le P\qquad\text{and}\qquad 32\,mt\,Q_2\le P^2,$$
--
--   then the table finds $y$ with probability at least
--
--   $$\frac{mt}{8P}.$$
--
--   Here "finds" means: some chain has a preimage of $y$ at some column $j<t$, and every chain with the same end also has a preimage of $y$ at column $j$, so that the stored representative of that end yields a preimage.
--
--   This is the single-table coverage estimate of a rigorous Fiat–Naor-type inverter for Lemma 2.3 (p.6). With $\ell$ independent tables, every value with a preimage is found except with probability $N(1-mt/8P)^\ell$. Choosing $mt\approx P^2/Q_2$ and $T\approx\ell t^2$ gives space $\widetilde O\bigl(\sqrt{N^3q(f)/T}\bigr)$.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, Lemma 2.3 (Fiat–Naor), p.6, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf ; Fiat–Naor 1999, https://doi.org/10.1137/S0097539795280512

import Mathlib
import Definitions.hex_d1.hex_2b.Def_RecoveryStorage3SUM_Rainbow

set_option autoImplicit false

namespace RecoveryStorage3SUM.Rainbow

theorem rainbow_coverage (P : ℕ) (hP : P.Prime) (g : ℕ → ℕ) (hg : ∀ x < P, g x < P) (m t y : ℕ)
    (hy : ∃ x < P, g x = y) (hmt : m * t ≤ P) (hQ : 32 * (m * t) * collCount P g ≤ P ^ 2) :
    (m * t : ℝ) / (8 * P) ≤ uprob (tableSpace P m t) (fun τ => Found P g τ.1 τ.2 y) := by sorry

end RecoveryStorage3SUM.Rainbow
