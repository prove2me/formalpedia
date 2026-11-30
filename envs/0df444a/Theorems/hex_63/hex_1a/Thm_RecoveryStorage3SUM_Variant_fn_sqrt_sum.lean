-- Prove2me | Theorems.hex_63.hex_1a.Thm_RecoveryStorage3SUM_Variant_fn_sqrt_sum
-- name    : RecoveryStorage3SUM.Variant.fn_sqrt_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:44.869932+00:00
-- url     : https://prove2.me/theorems/631a4624-62d1-460e-a3d7-a37cc859a577
-- title:
--   The Fiat–Naor space terms sum to $\tilde O(n^{2-\varepsilon})$
-- statement:
--   For runs that passed the load check, the space terms of Lemma 2.3 over all $JKL$ Fiat–Naor structures satisfy
--
--   $$\sum_{j,k,i}\sqrt{\frac{(2p_j)^3\,q(G^{(k)}_{i})}{T}}\le C(n+2)^{2-\varepsilon}\log^e(n+2)$$
--
--   for constants $C,e$ depending only on the construction. The proof combines the collision bound, the Cauchy–Schwarz inequality over the parts, and the parameter sizes.
--
--   This is the space computation of §5.1.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §5.1, p.13

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler in
/-- **[pure, arithmetic]** Under the load check, the FN space terms of all `JKL` structures sum to
`Õ(n^{2-ε})` (collision bound + Cauchy–Schwarz over the parts + parameter sizes). -/
theorem fn_sqrt_sum (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) :
    ∃ (e : ℕ) (C : ℝ), 0 < C ∧ ∀ (as bs : List ℤ), as.Nodup → bs.Nodup →
      bs.length = as.length → 1 ≤ as.length → ∀ (R : Finset ℤ)
      (runs : Fin (cfg.J as.length) →
        ℕ × (Fin (cfg.K as.length) → as.toFinset → Fin (cfg.L as.length))),
      (∀ j, runs j ∈ passingAttemptsP as.toFinset bs.toFinset R (cfg.Rp as.length)
        (theta as.length) (cfg.K as.length) (cfg.L as.length)) →
      ∑ x : Fin (cfg.J as.length) × Fin (cfg.K as.length) × Fin (cfg.L as.length),
          Real.sqrt (((2 * (runs x.1).1 : ℕ) : ℝ) ^ 3 *
            collisionProb (2 * (runs x.1).1) (gMap bs.toFinset R (runs x.1) x.2.1 x.2.2) /
              (cfg.T as.length : ℝ)) ≤
        C * ((as.length : ℝ) + 2) ^ (2 - (cfg.a : ℝ) / cfg.c) *
          Real.log ((as.length : ℝ) + 2) ^ e := by sorry

end RecoveryStorage3SUM.Variant
