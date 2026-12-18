-- Prove2me | Theorems.hex_b1.hex_1b.Thm_WilsonFactorials_hyper_fourth_mod_square
-- name    : WilsonFactorials.hyper_fourth_mod_square
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T07:16:25.239234+00:00
-- url     : https://prove2.me/theorems/b11bac68-980e-55f9-ba31-1a40aec47bd5
-- title:
--   Fourth power of the hyperfactorial modulo $p^2$
-- statement:
--   Let $H(n)=\prod_{k=1}^n k^k$ be the hyperfactorial. For every prime $p$, including $2$,
--   $$H(p-1)^4\equiv 1-2p\pmod{p^2}.$$
-- source:
--   Independent derivation and AI-assisted Lean formalization. Related result modulo p only: C. Aebi and G. Cairns, Wilson Theorems for Double-, Hyper-, Sub- and Super-factorials (2013), Theorem 5, p. 7, https://arxiv.org/abs/1302.3676. No priority claim.

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

theorem WilsonFactorials.hyper_fourth_mod_square (p : ℕ) (hp : p.Prime) :
    (WilsonFactorials.hyperFactorial (p - 1) : ℤ)^4 ≡ 1 - 2 * (p : ℤ) [ZMOD (p : ℤ)^2] := by sorry
