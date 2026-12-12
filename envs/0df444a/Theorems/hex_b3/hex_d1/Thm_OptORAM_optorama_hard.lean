-- Prove2me | Theorems.hex_b3.hex_d1.Thm_OptORAM_optorama_hard
-- name    : OptORAM.optorama_hard
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T19:47:44.845099+00:00
-- url     : https://prove2.me/theorems/b3d113e6-7d31-505f-b7f8-4a0247db9b49
-- title:
--   OptORAMa in its hard regime (intermediate for the headline)
-- statement:
--   Hard-regime core of the OptORAMa headline (Asharov et al., Theorem 9.2). Write ℓ = ⌊log₂ λ⌋, x = ⌊log₂ ℓ⌋, L = ⌈log₂ N⌉. Under the hypotheses of `OptORAM.optorama` and in the regime (N+1)^4 < ℓ^ℓ, (10(x+1))^4 ≤ w, 2^50 < L+1, there is a 1024-register ORAM machine with the same cost and space bound as `optorama` and, for every 1 ≤ T ≤ 2^w and every adaptive adversary, real history T(N+1)²ℓ^(-ℓ/2)-close to the ideal one for one simulator. Outside this regime (and for T = 0, T > 2^w and the PRF conjunct) `optorama` follows from `perfect_oram` or a halting machine.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Theorem 9.2 / Corollary 9.3

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM

namespace OptORAM

open OblivRAM

/-- **OptORAMa in its hard regime (intermediate for `OptORAM.optorama`).**
Write `ℓ = ⌊log₂ λ⌋`, `x = ⌊log₂ ℓ⌋`, `L = ⌈log₂ N⌉`. Under the hypotheses of `optorama`, and in
the regime where its bounds are not already met by a halting machine or by `perfect_oram`, namely
`(N+1)^4 < ℓ^ℓ` (i.e. `(N+1)² < ℓ^(ℓ/2)`), `(10(x+1))^4 ≤ w` and `2^50 < L + 1`, there is a
1024-register ORAM machine with
1. (cost) total cost at most `2^1200 · T · (L + L²/ℓ² + x^9 + 1)` for `T` accesses and addresses
   `< 2^1200 · (N + ℓ^12)` (worst case, as in `optorama`);
2. (random-oracle security) for every `1 ≤ T ≤ 2^w` and every adaptive adversary, the real history
   is `T (N+1)² ℓ^(-ℓ/2)`-close to the ideal one, for one simulator.
Outside this regime, and for `T = 0`, `T > 2^w` and the PRF conjunct, `optorama` follows from
`perfect_oram` or a halting machine (`Headline.optorama_of_hard`). -/
theorem optorama_hard (w N lam : ℕ) (hN : 1 ≤ N) (hNw : 32 * N ≤ 2 ^ w) (hlam : 2 ^ 16 ≤ lam)
    (hlam' : Nat.log 2 (Nat.log 2 lam) ≤ 2 ^ 16)
    (htriv : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam)
    (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w)
    (hL : 2 ^ 50 < Nat.clog 2 N + 1) :
    ∃ (M : Machine w 1021) (fuel : ℕ) (Sim : ℕ → PMF (List Trace)),
      CostBound N M fuel
        (fun T => 2 ^ 1200 * (T : ℝ) * ((Nat.clog 2 N : ℝ) +
          (Nat.clog 2 N : ℝ) ^ 2 / (Nat.log 2 lam : ℝ) ^ 2 +
          (Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + 1))
        (2 ^ 1200 * (N + Nat.log 2 lam ^ 12)) ∧
      ∀ (A : Adversary w N) (T : ℕ), 1 ≤ T → T ≤ 2 ^ w →
        Close (realExp M fuel A T) (idealExp Sim A T)
          ((T : ℝ) * ((N : ℝ) + 1) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹) := by
  sorry

end OptORAM
