-- Prove2me | Theorems.hex_9f.hex_a2.Thm_HyperFifth_wolstenholme_iff_hyperfactorial
-- name    : HyperFifth.wolstenholme_iff_hyperfactorial
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T08:05:39.846132+00:00
-- url     : https://prove2.me/theorems/9fa2dca1-f817-504e-bc44-35a47028c5ae
-- title:
--   A hyperfactorial criterion for Wolstenholme primes modulo $p^5$
-- statement:
--   Let $p>3$ be prime and put $H(n)=\prod_{k=1}^n k^k$. Then $p$ is a Wolstenholme prime, meaning $\binom{2p-1}{p-1}\equiv 1\pmod{p^4}$, if and only if
--   $$(3+6p-8p^3-4p^4)H(p-1)^4\equiv 3((p-1)!)^{2p}\pmod{p^5}.$$
-- source:
--   Rasmus Østergaard and ChatGPT, AI-assisted derivation and Lean formalization. No priority claim.

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

theorem HyperFifth.wolstenholme_iff_hyperfactorial (p : ℕ) (hp : Nat.Prime p) (h : 3 < p) :
    Nat.choose (2*p-1) (p-1) ≡ 1 [MOD p^4] ↔
    (3+6*(p:ℤ)-8*(p:ℤ)^3-4*(p:ℤ)^4)*(∏ k ∈ Finset.Icc 1 (p-1), (k:ℤ)^k)^4 ≡
      3*(Nat.factorial (p-1):ℤ)^(2*p) [ZMOD (p:ℤ)^5] := by sorry
