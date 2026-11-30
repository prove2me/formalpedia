-- Prove2me | Theorems.hex_66.hex_bf.Thm_RecoveryStorage3SUM_PR_fn_stored
-- name    : RecoveryStorage3SUM.PR.fn_stored
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:21:29.325023+00:00
-- url     : https://prove2.me/theorems/66bff696-bc6b-529b-90fb-cdd6987f665c
-- title:
--   Shape of the stored Fiat–Naor table does not depend on the coins
-- statement:
--   This lemma supports the Fiat–Naor build step `fn_one` (Algorithm 1, line 8) and belongs to the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** Coin-independent shape of `storedList`: the six header words, the length (independent of the coin values), and `numCoins ≤ length`.
--
--   It is used in the proof of `RecoveryStorage3SUM.PR.fn_one`, which builds one Fiat–Naor structure inside the host preprocessing program.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1, p.7

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RecoveryStorage3SUM.PR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR

/-- **[FN, pure]** Coin-independent shape of `storedList`: the six header words, the length
(independent of the coin values), and `numCoins ≤ length`. -/
theorem fn_stored (N T D : ℕ) (f : ℕ → ℕ) (dr dr' : ℕ → ℕ) :
    6 ≤ (storedList N T D f dr).length ∧
    (storedList N T D f dr).getD 0 0 = (if rainbowRegime (params N T D f) then 1 else 0) ∧
    (storedList N T D f dr).getD 1 0 = N ∧
    (storedList N T D f dr).getD 2 0 = (params N T D f).P ∧
    (storedList N T D f dr).getD 3 0 = (params N T D f).ell ∧
    (storedList N T D f dr).getD 4 0 = (params N T D f).m ∧
    (storedList N T D f dr).getD 5 0 = (params N T D f).t ∧
    numCoins (params N T D f) ≤ (storedList N T D f dr).length ∧
    (storedList N T D f dr).length = (storedList N T D f dr').length := by sorry

end RecoveryStorage3SUM.PR
