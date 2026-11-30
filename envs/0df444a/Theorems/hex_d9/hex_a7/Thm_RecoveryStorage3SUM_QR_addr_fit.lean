-- Prove2me | Theorems.hex_d9.hex_a7.Thm_RecoveryStorage3SUM_QR_addr_fit
-- name    : RecoveryStorage3SUM.QR.addr_fit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:14.001618+00:00
-- url     : https://prove2.me/theorems/d9a76350-2e52-554d-bcfd-f8fabe9447c5
-- title:
--   Address bound for the query regions
-- statement:
--   This lemma is part of the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** The fresh query regions and their cells fit below $2^{w-2}$.
--
--   Composing all phases yields the program whose existence is asserted by the corresponding `Variant` theorem.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

/-- Host address fit in `ok` mode: every fresh-region cell `gb + k + ub·m` with `k < ub` and
`m ≤ 2^(8 (bQ + bF) lg n)` is a valid host address, with room to spare. -/
theorem addr_fit (S : QSt) (hS : S.OK) : ∀ X : QCtx, X.S = S → ∀ (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ((X.gb + X.ub : ℕ) : ℤ) * 2 ^ (8 * (S.G.bQ + S.G.bF) * X.lgn) < 2 ^ (X.w - 2) := by sorry

end RecoveryStorage3SUM.QR
