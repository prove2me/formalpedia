-- Prove2me | Theorems.hex_b2.hex_53.Thm_RecoveryStorage3SUM_QR_ph_brute
-- name    : RecoveryStorage3SUM.QR.ph_brute
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:59:38.168051+00:00
-- url     : https://prove2.me/theorems/b2537dc3-6695-47fd-92a1-05de897b0671
-- title:
--   Query phase: brute force
-- statement:
--   This phase is part of the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** For a brute-force object ($n\le n_0$), answer every target by direct search.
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

/-- Brute mode (`n ≤ n0`): `ANS[i] = ∃ a ∈ A′, b ∈ B′, a + b = cs[i]` by a triple loop. -/
theorem ph_brute (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Z : ZS), Hdr X Z → modeTag X.st = 0 →
      ZRuns E X.w ph Z (k₀ * shBrute X) (AnsRdy X) := by sorry

end RecoveryStorage3SUM.QR
