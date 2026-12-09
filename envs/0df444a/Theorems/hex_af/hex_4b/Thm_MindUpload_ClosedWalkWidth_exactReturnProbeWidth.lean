-- Prove2me | Theorems.hex_af.hex_4b.Thm_MindUpload_ClosedWalkWidth_exactReturnProbeWidth
-- name    : MindUpload.ClosedWalkWidth.exactReturnProbeWidth
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T12:33:52.86132+00:00
-- url     : https://prove2.me/theorems/af4bbab0-5216-51b0-bbca-6f931c5c438c
-- title:
--   Minimum excursion width of a zero-net probe with two asymmetric increments
-- statement:
--   A simple embodied-model benchmark probes a one-dimensional simulated coordinate without leaving a bounded interval. At each tick the probe applies either a displacement of $+p$ or one of $-q$. Here $p$ and $q$ are fixed coprime positive integers. Exactly $p+q$ ticks are taken, and the final coordinate must equal the starting coordinate. One may choose the starting integer coordinate and the order of the displacements, but there are no zero steps or intermediate resets.
--
--   Prove that a probe with all coordinates in the integer interval $[0,W]$ exists if and only if
--   $$W\ge p+q-1.$$
--   The initial and final coordinates count when checking the interval. For example, with increments $+2$ and $-3$, the trajectory $0,2,4,1,3,0$ achieves width $4$, and no trajectory of the prescribed length fits in width $3$.
--
--   The cited guide recommends testing models through sensorimotor loops. This mathematical probe controls the minimal excursion of a chosen deterministic input; it does not model biological dynamics, feedback delays, energy cost, or physical safety.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Fintype.Card

namespace MindUpload.ClosedWalkWidth

def Probe (p q width : ℕ) (g : ℕ → ℕ) : Prop :=
  g (p+q) = g 0 ∧
  (∀ i, i ≤ p+q → g i ≤ width) ∧
  (∀ i, i < p+q → g (i+1) = g i + p ∨ g (i+1) + q = g i)

end MindUpload.ClosedWalkWidth

namespace MindUpload.ClosedWalkWidth

theorem exactReturnProbeWidth (p q width : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hc : Nat.Coprime p q) :
    (∃ g : ℕ → ℕ, Probe p q width g) ↔ p+q-1 ≤ width := by sorry

end MindUpload.ClosedWalkWidth
