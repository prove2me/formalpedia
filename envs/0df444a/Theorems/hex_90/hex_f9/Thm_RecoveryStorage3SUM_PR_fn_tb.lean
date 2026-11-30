-- Prove2me | Theorems.hex_90.hex_f9.Thm_RecoveryStorage3SUM_PR_fn_tb
-- name    : RecoveryStorage3SUM.PR.fn_tb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:21:26.836193+00:00
-- url     : https://prove2.me/theorems/90f94cb5-866e-5f8b-afbe-222a51bfeaf9
-- title:
--   The Fiat–Naor preprocessing time bound fits the host width
-- statement:
--   This lemma supports the Fiat–Naor build step `fn_one` (Algorithm 1, line 8) and belongs to the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** The guest time bound fits: `gTP ≤ 2^W` from the last `WidthOK` fact.
--
--   It is used in the proof of `RecoveryStorage3SUM.PR.fn_one`, which builds one Fiat–Naor structure inside the host preprocessing program.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1, p.7

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RecoveryStorage3SUM.PR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR

/-- **[FN, pure]** The guest time bound fits: `gTP ≤ 2^W` from the last `WidthOK` fact. -/
theorem fn_tb (C : ℝ) (e N T R W : ℕ) (f : ℕ → ℕ) (hC : 0 < C) (hN : 1 ≤ N) (hNR : N ≤ 4 * R)
    (hT : 1 ≤ T) (hW : (⌈C⌉₊ + 1) ^ 2 * (4 * R + 2) ^ (2 * e + 4) ≤ 2 ^ W) :
    gTP C e N T f ≤ 2 ^ W := by sorry

end RecoveryStorage3SUM.PR
