-- Prove2me | Theorems.hex_b7.hex_e6.Thm_TCS7167PackedSubsetSum_distinguishing_to_selector_parity
-- name    : TCS7167PackedSubsetSum.distinguishing_to_selector_parity
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:15:29.446901+00:00
-- url     : https://prove2.me/theorems/b7e6dc67-0028-5b7b-96e8-b802acf4f31e
-- title:
--   Exact conversion from public subset-sum distinguishing to selector-parity prediction
-- statement:
--   For every test of the full public weights and target modulo 2^m, every fixed selector and every fixed mask, a predictor using one test invocation predicts their overlap parity with probability one half plus the signed planted-minus-uniform gap divided by m. A fixed fair-bit budget with 2^ell index codes gives the same identity with denominator 2^ell.
-- source:
--   Inspired by the overlap-parity reduction in Russell Impagliazzo and Moni Naor, Efficient Cryptographic Schemes Provably as Secure as Subset Sum, Journal of Cryptology 9 (1996), section 2, theorem 2.2, https://www.wisdom.weizmann.ac.il/~naor/PAPERS/subset.pdf#page=7. The exact dyadic-layer identity for the packed game, including the fixed-tape variant and fixed-selector, fixed-mask guarantees, is proved here.

import Definitions.hex_4f.hex_d0.Def_TCS7167_ParityProbe

open Atlas500.B TCS7167PackedSubsetSum TCS7167ParityProbe

theorem TCS7167PackedSubsetSum.distinguishing_to_selector_parity :
  ∀ (n m : ℕ), 0 < m → ∀ (D : Rows n m → Modulus m → Bool) (x mask : Cube n),
  let gap := (avg fun a => indicator (D a (value a x) = true)) -
    (avg fun a => avg fun t => indicator (D a t = true))
  success D x mask = 1/2 + gap/m ∧
    ∀ ell : ℕ, m ≤ 2^ell → fixedSuccess ell D x mask = 1/2 + gap/(2:ℝ)^ell := by sorry
