-- Prove2me | Theorems.hex_c8.hex_e0.Thm_PvsNP_delayed_write_track_has_exact_netlist
-- name    : PvsNP.delayed_write_track_has_exact_netlist
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T22:16:35.730103+00:00
-- url     : https://prove2.me/theorems/c8e0cfb0-968e-5e4a-b333-f86bb96a5227
-- title:
--   Delayed permanent writes admit one exact answer-track netlist
-- statement:
--   Stage k can write one permanent Boolean answer per index j at site (k+2)^2+j, with j at most the integer base-two logarithm of k+2. Every such write occurs at or after (k+2) raised to the integer base-two logarithm of k+2. For any horizon h, set w to one plus the integer base-two logarithm of h and J to the integer square root of that logarithm. There is one Boolean gate list of fan-in at most two and length at most (6w+4) 2^(J+1) (J+1)+1 that returns the exact persistent answer for every time and site through h. The input consists of two w-bit little-endian words for remaining time and site.
-- source:
--   Sparse time-stamped write records, a binary threshold comparator, and a binary equality test.

import Mathlib

set_option autoImplicit false

theorem PvsNP.delayed_write_track_has_exact_netlist (stamp : ℕ × ℕ → Option (ℕ × Bool))
    (fit : ∀ (key : ℕ × ℕ) (τ : ℕ) (bit : Bool), stamp key = some (τ, bit) →
      (key.1 + 2) ^ (key.1 + 2).log2 ≤ τ ∧ key.2 ≤ (key.1 + 2).log2)
    (h : ℕ) :
    let w := h.log2 + 1
    let j := h.log2.sqrt
    let word := fun n : ℕ => n.bits ++ List.replicate (w - n.bits.length) false
    let gateValue := fun (g : ℕ × ℕ × ℕ) (registers : List Bool) =>
      let a := registers[g.2.1]?.getD false
      let b := registers[g.2.2]?.getD false
      if g.1 = 0 then false
      else if g.1 = 1 then true
      else if g.1 = 2 then !a
      else if g.1 = 3 then a && b
      else if g.1 = 4 then a || b
      else a
    ∃ gates : List (ℕ × ℕ × ℕ),
      (∀ i, (hi : i < gates.length) →
        let g := gates[i]
        if g.1 < 2 then True
        else g.2.1 < 2 * w + i ∧ (3 ≤ g.1 ∧ g.1 ≤ 4 → g.2.2 < 2 * w + i)) ∧
      gates.length ≤ (6 * w + 4) * (2 ^ (j + 1) * (j + 1)) + 1 ∧
      ∀ t ≤ h, ∀ site ≤ h,
        ((gates.foldl (fun bits g => gateValue g bits :: bits) (word (h - t) ++ word site)).head?
          |>.getD false) = true ↔
          ∃ (key : ℕ × ℕ) (τ : ℕ), stamp key = some (τ, true) ∧
            τ ≤ t ∧ (key.1 + 2) ^ 2 + key.2 = site := by
  sorry
