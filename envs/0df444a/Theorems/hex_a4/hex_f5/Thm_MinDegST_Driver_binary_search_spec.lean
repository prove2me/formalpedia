-- Prove2me | Theorems.hex_a4.hex_f5.Thm_MinDegST_Driver_binary_search_spec
-- name    : MinDegST.Driver.binary_search_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T00:13:13.487004+00:00
-- url     : https://prove2.me/theorems/a4f5cc7f-9de9-5f22-a27d-0f0c3d308ea2
-- title:
--   Binary search over degree thresholds
-- statement:
--   The binary search over thresholds writes a spanning tree found at a threshold no larger than any threshold satisfying the (monotone) predicate.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Theorem 1.1

import Definitions.hex_fb.hex_77.Def_MinDegST_DriverProgram

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

theorem binary_search_spec {Vo : ℕ} {q : Par} {Has : ℕ → Prop} {σ : Regs} {Q : ℕ → Regs → Prop}
    (H : Hyp q Vo Has) (mono : ∀ a b, Has a → a ≤ b → Has b) (top : Has (q.n - 1))
    (hq : Static q σ) (h23 : σ 23 = (q.BL : ℤ)) (hz : ∀ a, q.BL ≤ a → σ a = 0)
    (hQ : ∀ t σ' F, t ≤ Csearch q → Found q Has F → σ' 1 = (q.BS : ℤ) →
      σ' q.BS = ((2 * (q.n - 1) : ℕ) : ℤ) → EMem σ' (q.BS + 1) F → Q t σ') :
    Runs Vo (search q.P1 q.P2) σ Q := by
  sorry

end MinDegST.Driver
