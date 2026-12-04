-- Prove2me | Theorems.hex_cc.hex_87.Thm_LefebvreLemmas_comb_schur_number_two
-- name    : LefebvreLemmas.comb_schur_number_two
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:28:45.222957+00:00
-- url     : https://prove2.me/theorems/cc87c5c3-6883-5bfb-89f6-deb2b6eebb2b
-- title:
--   Schur number two
-- statement:
--   Every $c:\mathbb{N}\to\{0,1\}$ admits $1\le x\le y$ with $x+y\le 5$ and $c(x)=c(y)=c(x+y)$, and some $c$ admits no such $x,y$ with $x+y\le 4$. Thus the Schur number $S(2)$ equals $4$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore
--   Classical: smallest case of Schur's theorem (I. Schur, 1916).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_schur_number_two :
    (∀ c : ℕ → Bool, ∃ x y, 1 ≤ x ∧ x ≤ y ∧ x + y ≤ 5 ∧ c x = c y ∧ c x = c (x + y)) ∧
    (∃ c : ℕ → Bool, ∀ x y, 1 ≤ x → x ≤ y → x + y ≤ 4 → ¬ (c x = c y ∧ c x = c (x + y))) := by sorry
end LefebvreLemmas
