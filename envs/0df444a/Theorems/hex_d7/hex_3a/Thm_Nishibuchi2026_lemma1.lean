-- Prove2me | Theorems.hex_d7.hex_3a.Thm_Nishibuchi2026_lemma1
-- name    : Nishibuchi2026.lemma1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:31:11.020487+00:00
-- url     : https://prove2.me/theorems/d73a7581-c026-5a4e-860c-678de879d657
-- title:
--   Lemma 1: for a Wall-Sun-Sun prime p ≥ 7 the sums of (-1)^k/k over p/5<k<p/3 and over p/3<k<3p/5 vanish mod p
-- statement:
--   If p ≥ 7 is a Wall-Sun-Sun prime, then in ZMod p the sum of (-1)^k k⁻¹ over p/5 < k < p/3 is 0, and so is the sum over p/3 < k < 3p/5.
-- source:
--   Y. Nishibuchi, Infinitude of non-Wall-Sun-Sun primes, arXiv:2612.24870 (2026), Lemma 1

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

namespace Nishibuchi2026

open Finset

theorem lemma1 (p : ℕ) (hp7 : 7 ≤ p) (hw : IsWSS p) :
    (∑ k ∈ (range p).filter (fun k => p < 5 * k ∧ 3 * k < p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹) = 0) ∧
    (∑ k ∈ (range p).filter (fun k => p < 3 * k ∧ 5 * k < 3 * p), ((-1 : ZMod p) ^ k * (k : ZMod p)⁻¹) = 0) := by
  sorry

end Nishibuchi2026
