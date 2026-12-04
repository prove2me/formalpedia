-- Prove2me | Theorems.hex_5a.hex_3d.Thm_MinDegST_Driver_bounds_spec
-- name    : MinDegST.Driver.bounds_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T00:13:11.214266+00:00
-- url     : https://prove2.me/theorems/5a3dafd5-4014-5b04-9129-2a931dc9069c
-- title:
--   Bounds phase of the driver
-- statement:
--   The bounds phase computes the word bound, the two clock budgets and related quantities, changing only a fixed set of registers, in a number of steps logarithmic in $n$ plus a constant.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Theorem 1.1

import Definitions.hex_fb.hex_77.Def_MinDegST_DriverProgram

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

theorem bounds_spec {Vo n m W Z C K1 K2 c2 V T1 T2 : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}
    (hn : 2 ≤ n) (hW : 1 ≤ W)
    (hV : V = (2 * (n + m + 2)) ^ W + Z) (hT1e : T1 = K1 * (m * n + 1))
    (hT2e : T2 = K2 * (m * Nat.size (n + 2) ^ c2 + 1))
    (hVVo : V + 2 ≤ Vo) (h100 : 100 ≤ Vo) (hT1 : T1 ≤ Vo) (hT2 : T2 ≤ Vo)
    (mn1 : m * n + 1 ≤ Vo) (mL : m * Nat.size (n + 2) ^ c2 + 1 ≤ Vo)
    (K1V : K1 ≤ Vo) (K2V : K2 ≤ Vo) (CV : C ≤ Vo) (CnV : C * n ≤ Vo)
    (s2 : σ 2 = n) (s3 : σ 3 = ((1 : ℕ) : ℤ)) (s4 : σ 4 = m) (s5 : σ 5 = ((0 : ℕ) : ℤ))
    (hQ : ∀ t σ', t ≤ 4 * Nat.size (n + 2) + W + c2 + 30 → σ' 13 = (V : ℤ) → σ' 14 = (T1 : ℤ) → σ' 15 = (T2 : ℤ) →
      σ' 16 = ((C * n : ℕ) : ℤ) → σ' 17 = ((V + 1 : ℕ) : ℤ) →
      (∀ a, (a < 13 ∨ 18 ≤ a) → (a < 33 ∨ 39 ≤ a) → σ' a = σ a) → Q t σ') :
    Runs Vo (bounds W Z C K1 K2 c2) σ Q := by
  sorry

end MinDegST.Driver
