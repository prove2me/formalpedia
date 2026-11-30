-- Prove2me | Theorems.hex_75.hex_45.Thm_RecoveryStorage3SUM_QR_ph_fft
-- name    : RecoveryStorage3SUM.QR.ph_fft
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:58.648137+00:00
-- url     : https://prove2.me/theorems/7545a46c-0e2e-401f-9183-ad13a3048b2a
-- title:
--   Query phase: residue counts by FFT
-- statement:
--   This phase is part of the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** For a run with prime $p$, compute $\mathrm{cong}(r)$ for all $r<p$ by running the FFT program of Lemma 2.1 through the interpreter.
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

/-- Run `j`: `cong_j(r)` for all `r < p_j` by the FFT guest `mainHS` through the interpreter. -/
theorem ph_fft (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ j < X.JJ, ∀ Z : ZS, BkInv X Rl runs dr j Z →
        ZRuns E X.w ph Z (k₀ * shFft X) (CgInv X Rl runs dr j) := by sorry

end RecoveryStorage3SUM.QR
