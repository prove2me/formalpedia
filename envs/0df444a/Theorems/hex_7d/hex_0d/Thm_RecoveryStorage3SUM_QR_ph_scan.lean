-- Prove2me | Theorems.hex_7d.hex_0d.Thm_RecoveryStorage3SUM_QR_ph_scan
-- name    : RecoveryStorage3SUM.QR.ph_scan
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:32.862342+00:00
-- url     : https://prove2.me/theorems/7d0dbe74-8063-505c-bf03-c1d623ff901b
-- title:
--   Query phase: offsets
-- statement:
--   This phase is part of the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** Scan the stored layout and record, for every run, its prime and the offsets of its parts and Fiat–Naor tables.
--
--   **Form.** For the static data of the construction there is host code in the verified structured language, depending only on that static data, such that from every memory state satisfying the invariant of the preceding phases it runs to a state satisfying the invariant of this phase, within a constant times the phase's cost shape. The code is coin-free unless the phase draws the coins of the sampler, in which case its coin draws are exactly the sampler's.
--
--   Composing all phases yields the program whose existence is asserted by the corresponding `Variant` theorem.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

/-- `ok` mode: header words, `Mx`, `gb`, `ub`, primes and part/table offsets of all runs. -/
theorem ph_scan (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ Z : ZS, Hdr X Z → ZRuns E X.w ph Z (k₀ * shScan X) (Scanned X Rl runs dr) := by sorry

end RecoveryStorage3SUM.QR
