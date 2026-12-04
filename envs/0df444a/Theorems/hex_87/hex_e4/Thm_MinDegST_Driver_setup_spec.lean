-- Prove2me | Theorems.hex_87.hex_e4.Thm_MinDegST_Driver_setup_spec
-- name    : MinDegST.Driver.setup_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T00:13:12.265005+00:00
-- url     : https://prove2.me/theorems/87e4bce4-244e-559c-b037-5d6dcb2bc218
-- title:
--   Set-up phase of the driver
-- statement:
--   The set-up phase builds the memory layout, the numeric bounds and the adjacency matrix; afterwards the static memory is in place and every cell from the first free block on is zero.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Theorem 1.1

import Definitions.hex_fb.hex_77.Def_MinDegST_DriverProgram

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

theorem setup_spec {Vo n B W Z C K1 K2 c2 B1 : ℕ} {E : List (ℕ × ℕ)} {P1 P2 : List Op}
    {Has : ℕ → Prop} {σ : Regs} {Q : ℕ → Regs → Prop}
    (H : Hyp (parOf n E B W Z C K1 K2 c2 B1 P1 P2) Vo Has)
    (hW : 1 ≤ W) (hK1 : 1 ≤ K1) (hK2 : 1 ≤ K2)
    (h1 : σ 1 = B) (h0 : σ 0 = (2 + 2 * E.length : ℕ)) (h2 : σ 2 = n)
    (h3 : σ 3 = ((1 : ℕ) : ℤ)) (h4 : σ 4 = E.length) (h5 : σ 5 = ((0 : ℕ) : ℤ))
    (h18 : σ 18 = (B + 3 : ℕ)) (h19 : σ 19 = (2 * E.length : ℕ)) (hE : EMem σ (B + 3) E)
    (hz : ∀ a, B + (2 + 2 * E.length) + 32 ≤ a → σ a = 0)
    (hQ : ∀ t σ', t ≤ setupCost n E.length W c2 →
      Static (parOf n E B W Z C K1 K2 c2 B1 P1 P2) σ' →
      σ' 23 = ((parOf n E B W Z C K1 K2 c2 B1 P1 P2).BL : ℤ) →
      (∀ a, (parOf n E B W Z C K1 K2 c2 B1 P1 P2).BL ≤ a → σ' a = 0) → Q t σ') :
    Runs Vo (setup W Z C K1 K2 c2) σ Q := by
  sorry

end MinDegST.Driver
