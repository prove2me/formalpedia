-- Prove2me | Theorems.hex_91.hex_a1.Thm_P11ATheorem
-- name    : P11ATheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T00:15:57.105927+00:00
-- url     : https://prove2.me/theorems/91a1b91b-920c-575b-a9cf-e570c7c0b997
-- title:
--   Exact first missed degree of a binary polynomial residue table
-- statement:
--   For a finite table of moduli $m_i=2^{a_i}u_i$ with $u_i$ odd, the smallest degree of a nonzero binary polynomial divisible by every $X^{m_i}-1$ is exactly $\sum_{d\mid u_i\text{ for some }i}\varphi(d)2^{\max_{i:d\mid u_i}a_i}$. Below that degree the table detects every nonzero polynomial, and at the threshold there is a simultaneous miss.
-- source:
--   P11, 6 December 2026, odd-order coverage, 10:32 UTC.

import Definitions.hex_a2.hex_91.Def_P11AResult

theorem P11ATheorem : ∀ t : Finset OddOrder.Entry, (∀ e ∈ t, Odd e.2) → OddOrder.Threshold t := by sorry
