-- Prove2me | Theorems.hex_52.hex_cc.Thm_OptHT_cuckoo_ht_x_trace
-- name    : OptHT.cuckoo_ht_x_trace
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T22:56:20.450388+00:00
-- url     : https://prove2.me/theorems/52cc636b-6a59-5ed6-8c2b-83d3773d70c5
-- title:
--   Oblivious Cuckoo hashing with exported stash and a predictable build trace
-- statement:
--   (R1 table). The conclusion of the accepted `OptHT.cuckoo_ht_x` (tagged
--   960-register table family: the full-scan table for `4n ≤ 2^1100`, the cuckoo table otherwise; stash of
--   `min(4(s+1), n)` slots; cost/space bounds; `HTSecureX` with `ε = 4(s+1)!/(32n)^(s+1)`) plus: for every
--   tag there is a trace `tb` such that for every distinct-key input, `Pr_{O,π}[Build outcome ≠ some(_,_,tb)] ≤ ε`.
--   Proof: the cuckoo_ht_x library with the trace part from the white-box spec (`SpecX.build` fixes the trace on
--   the good event `GoodC`, same bound); the scan table's Build is deterministic with trace `[]`.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Section 8 (CombHT), Section 9 (use inside the ORAM)

import Mathlib
import Definitions.hex_fb.hex_11.Def_OblivHT2

-- Rationale: the regime-R1 cuckoo/scan table of comb_ht_xa needs, besides cuckoo_ht_x, that its build trace is fixed except with small probability; its proof is the cuckoo_ht_x library (~0.6 MB), so it lives in its own file.

set_option autoImplicit false

namespace OptHT

open OblivRAM OblivHT OblivHT2


/-- **`cuckoo_ht_x` with an almost-constant build trace.** The conclusion of the accepted
`OptHT.cuckoo_ht_x` (tagged 960-register cuckoo/scan table family with exported stash of
`min (4(s+1)) n` slots, cost and space bounds, `HTSecureX` with error `ε = 4(s+1)!/(32n)^(s+1)`),
together with: for every tag there is a trace `tb` such that, for every input with distinct keys,
the Build outcome (over a uniform oracle and a uniform input order) is `some (_, _, tb)` except with
probability at most the same `ε`. -/
theorem cuckoo_ht_x_trace (w n s : ℕ) (hw : 1 ≤ w) (hn : 1 ≤ n) (hnw : 32 * n ≤ 2 ^ w) :
    ∃ (M : ℕ → ℕ → Machine w 960) (fuel : ℕ), ∀ τ b : ℕ, τ < 2 ^ w → b + 2 ≤ 2 ^ w →
      QueriesWithin (M τ b) τ b 2 ∧
      HTCostX n (min (4 * (s + 1)) n) 0 (M τ b) fuel (2 ^ 1100 * n * (Nat.clog 2 n + 1))
        (2 ^ 1100) (2 ^ 1100 * n * (Nat.clog 2 n + 1)) (2 ^ 1100 * n) ∧
      HTSecureX n (min (4 * (s + 1)) n) 0 (M τ b) fuel
        (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) ∧
      ∃ tb : Trace, ∀ I : Fin n → Elem w, DistinctKeys I →
        (((PMF.uniformOfFintype (Oracle w)).bind fun O =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
            (M τ b).run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))).toOuterMeasure
          {y | ¬ ∃ r m, y = some (r, m, tb)}).toReal ≤
          4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  sorry

end OptHT
