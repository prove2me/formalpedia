-- Prove2me | Theorems.hex_69.hex_23.Thm_RecoveryStorage3SUM_PR_cost_ok
-- name    : RecoveryStorage3SUM.PR.cost_ok
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:45:47.342224+00:00
-- url     : https://prove2.me/theorems/6923da1d-d451-4c51-bc6c-4397faed1b3a
-- title:
--   Preprocessing cost is $\tilde O(n^2)$
-- statement:
--   This lemma is part of the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** The sum of the cost shapes of all preprocessing phases is at most $C(n+2)^2\log^e(n+2)$ on every coin sequence; the Fiat–Naor builds are bounded through the space terms of Lemma 2.3 and the load check.
--
--   Composing all phases yields the program whose existence is asserted by the corresponding `Variant` theorem.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1, p.7

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RecoveryStorage3SUM.PR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

/-- **[pure, real analysis]** the summed cost shapes are `Õ(n²)` (uses `fn_sqrt_sum`,
`fn_param_bounds`, the guest `spec` for `|storedList| ≤ S`). -/
theorem cost_ok (cfg : VCfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hD : 1 ≤ cfg.D)
    (H kp : ℕ) (Gd : Guest cfg.D) (b κ : ℕ) :
    ∃ (e : ℕ) (C : ℝ), 0 < C ∧ ∀ X : PCtx, X.S = ⟨cfg, Gd, b⟩ → X.Good →
      (X.cfg.n0 < X.n → ∀ runsL, X.att.1 = some runsL → ∀ j,
        X.runsOf runsL j ∈ passingAttemptsP X.as.toFinset X.bs.toFinset X.Rl.toFinset X.Rp
          (theta X.n) X.K X.L) →
      κ * X.shapeAll + 101 ≤ softSteps C 2 e X.n := by sorry

end RecoveryStorage3SUM.PR
