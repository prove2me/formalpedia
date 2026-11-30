-- Prove2me | Theorems.hex_6b.hex_46.Thm_RecoveryStorage3SUM_QR_t1a_lay
-- name    : RecoveryStorage3SUM.QR.t1a_lay
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:31.716492+00:00
-- url     : https://prove2.me/theorems/6b4641af-d98b-5a3a-a056-aff9c0499a84
-- title:
--   Layout of a stored Fiat–Naor table
-- statement:
--   This lemma is part of the per-target phase (Algorithm 3, lines 5–12) and belongs to the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** The stored FN table `(k, i)` of run `j`: its length word at `tabStart` followed by its words.
--
--   The target-phase theorems combine into the phase theorem `RecoveryStorage3SUM.QR.ph_tgt`. Composing all phases then yields the query program asserted by `RecoveryStorage3SUM.Variant.query_ram`.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR

/-- The stored FN table `(k, i)` of run `j`: its length word at `tabStart` followed by its words. -/
theorem t1a_lay (X : QCtx) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ)
    (k : Fin X.KK) (i : Fin X.LL) :
    tabStart X Rl runs dr j k i + 1 + (tbl X Rl runs dr j k i).length ≤ X.W ∧
    X.ws.getD (tabStart X Rl runs dr j k i) 0 = (tbl X Rl runs dr j k i).length ∧
    ∀ z < (tbl X Rl runs dr j k i).length,
      X.ws.getD (tabStart X Rl runs dr j k i + 1 + z) 0 = (tbl X Rl runs dr j k i).getD z 0 := by sorry

end RecoveryStorage3SUM.QR
