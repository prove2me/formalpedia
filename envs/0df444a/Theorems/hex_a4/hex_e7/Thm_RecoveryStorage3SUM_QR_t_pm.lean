-- Prove2me | Theorems.hex_a4.hex_e7.Thm_RecoveryStorage3SUM_QR_t_pm
-- name    : RecoveryStorage3SUM.QR.t_pm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:59:43.726573+00:00
-- url     : https://prove2.me/theorems/a4e71815-2d9f-5a23-a81e-9e63b765ddcc
-- title:
--   The padded map $G_i^{(k)}$ as a host subroutine
-- statement:
--   This lemma is part of the per-target phase (Algorithm 3, lines 5–12) and belongs to the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** The padded map `G_i^(k)(x)` of run `j` for `x ≥ 0`, computed from the stored part, `B` and the `C⋆` bitmap (input `x` in variable 58, output in variable 53).
--
--   The target-phase theorems combine into the phase theorem `RecoveryStorage3SUM.QR.ph_tgt`. Composing all phases then yields the query program asserted by `RecoveryStorage3SUM.Variant.query_ram`.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

/-- The padded map `G_i^(k)(x)` of run `j` for `x ≥ 0`, computed from the stored part, `B` and the
`C⋆` bitmap (input `x` in variable 58, output in variable 53). -/
theorem t_pm (S : QSt) (hS : S.OK) : ∃ pm : HS, pm.CoinFree ∧ pm.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) (Z : ZS),
      (∀ q, 1 ≤ q → q < X.gb → Z.e q = X.Z0.e q) → BitOK X Rl Z.e →
      Z.v vN = X.n → Z.v vMX = X.Mx → Z.v vGB = X.gb → Z.v vUB = X.ub → Z.v vP = (runs j).1 →
      Z.v vOP = 1 + partStart X Rl runs dr j k i →
      ∀ x : ℕ, (x : ℤ) < 2 ^ (X.w - 2) → Z.v vPMI = x →
      ZRuns E X.w pm Z k₀ (fun Z' => Z'.v vPMO =
          (paddedMap (part ((runs j).2 k) i) X.bs.toFinset Rl.toFinset (runs j).1 x : ℤ) ∧
        (∀ y : Fin NV, (y : ℕ) < 56 → y ≠ vPMO → Z'.v y = Z.v y) ∧ Z'.a = Z.a ∧ Z'.e = Z.e) := by sorry

end RecoveryStorage3SUM.QR
