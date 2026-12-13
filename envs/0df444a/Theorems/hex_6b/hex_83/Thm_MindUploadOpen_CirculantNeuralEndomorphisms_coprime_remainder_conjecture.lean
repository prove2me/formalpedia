-- Prove2me | Theorems.hex_6b.hex_83.Thm_MindUploadOpen_CirculantNeuralEndomorphisms_coprime_remainder_conjecture
-- name    : MindUploadOpen.CirculantNeuralEndomorphisms.coprime_remainder_conjecture
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:17:59.058956+00:00
-- url     : https://prove2.me/theorems/6b83c3e2-16bd-564d-be0c-c44778f47b48
-- title:
--   Open Conjecture 5.1: the remaining remainders for coprime circulant codes
-- statement:
--   This is the conjecture that for all natural numbers n, p, d, r satisfying 2<p<n-1, with p and n coprime, n=pd+r, and 2<r<p, the number of neural-ring endomorphisms of the circulant code is 3n.
-- source:
--   Neha Gupta and Suhith K N, Neural Codes and Neural ring endomorphisms, arXiv:2106.06565v3, 20 September 2023, https://arxiv.org/html/2106.06565v3 . Conjecture 5.1. All the remaining coprime remainders are one goal. Conjecture 5.2 for p dividing n is a different assertion and is not included.

import Definitions.hex_e9.hex_79.Def_MOP_CirculantNeuralEndomorphisms

noncomputable section
open MindUploadOpen.CirculantNeuralEndomorphisms

theorem MindUploadOpen.CirculantNeuralEndomorphisms.coprime_remainder_conjecture
    (n p d r : ℕ) (hp : 2 < p) (hpn : p < n - 1)
    (hcoprime : Nat.Coprime p n) (hn : n = p * d + r)
    (hr : 2 < r ∧ r < p) :
    endomorphismCount n p = 3 * n := by
  sorry
