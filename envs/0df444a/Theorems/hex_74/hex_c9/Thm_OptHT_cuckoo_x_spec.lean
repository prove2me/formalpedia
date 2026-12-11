-- Prove2me | Theorems.hex_74.hex_c9.Thm_OptHT_cuckoo_x_spec
-- name    : OptHT.cuckoo_x_spec
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T12:30:57.083686+00:00
-- url     : https://prove2.me/theorems/74c9f8cd-607f-5687-9dae-561785abca55
-- title:
--   Cuckoo hashing machine meeting the white-box CuckooSpec interface
-- statement:
--   (P1). For `4n > 2^1100` and `32n ≤ 2^w` there is a 960-register cuckoo-hashing
--   machine meeting the white-box interface `CuckooSpec` (two-choice hash into `2^j` bins, `j = ⌈log₂ n⌉+4`,
--   good event "cuckoo assignment with ≤ s unassigned", exported stash of `min(4(s+1), n)` slots), with
--   build/extract trace lengths `≤ 2^1100·n·(⌈log₂ n⌉+1)`, lookup traces of length 24, addresses
--   `< 2^1100·n`, and `Pr_O[¬GoodC] ≤ 4(s+1)!/(32n)^(s+1)` for distinct-key inputs.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Section 8 (Theorem 8.8, CombHT); intermediate lemma of the comb_ht_x proof

import Mathlib
import Definitions.hex_4f.hex_5a.Def_OblivHTSpec

-- Rationale: the large-regime cuckoo table (pile and merged stash of CombHT) as a white-box sub-table; its proof is the cuckoo_ht_x machine library (~0.8 MB flattened), so it must live in its own file.

set_option autoImplicit false

namespace OptHT

open OblivRAM OblivHT OblivHT2 OblivHTSpec

/-- **White-box cuckoo sub-table (large regime).** For `4n > 2^1100` and `32n ≤ 2^w`, with
`j = ⌈log₂ n⌉ + 4` and `m = min (4(s+1)) n` exported stash slots, there is a `960`-register
machine meeting `CuckooSpec` (hash `hsh j`, good event `GoodC j s`), whose build and extract traces
have length `≤ 2^1100·n·(⌈log₂ n⌉+1)`, whose lookup traces have length `24`, all of whose spec
traces touch addresses `< 2^1100·n`, and `Pr_O[¬GoodC j s O I] ≤ 4(s+1)!/(32n)^(s+1)`. -/
theorem cuckoo_x_spec (w n s : ℕ) (hnw : 32 * n ≤ 2 ^ w) (hbig : 2 ^ 1100 < 4 * n) :
    ∃ (M : Machine w 960) (fuel : ℕ)
      (Rep : Oracle w → (Fin n → Elem w) → Regs w 960 → Mem w → Prop)
      (St : (Fin n → Option (Bins (Nat.clog 2 n + 4))) → Finset (Fin n)) (tb te : Trace)
      (LT : Bins (Nat.clog 2 n + 4) → Trace),
      CuckooSpec M id fuel (Nat.clog 2 n + 4) (min (4 * (s + 1)) n) s Rep St tb te LT ∧
      tb.length ≤ 2 ^ 1100 * n * (Nat.clog 2 n + 1) ∧
      te.length ≤ 2 ^ 1100 * n * (Nat.clog 2 n + 1) ∧
      (∀ b, (LT b).length = 24) ∧
      (∀ e ∈ tb ++ te, e.2 < 2 ^ 1100 * n) ∧ (∀ b, ∀ e ∈ LT b, e.2 < 2 ^ 1100 * n) ∧
      ∀ I : Fin n → Elem w, DistinctKeys I →
        ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure
          {O | ¬ GoodC (Nat.clog 2 n + 4) s O I}).toReal ≤
          4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  sorry

end OptHT
