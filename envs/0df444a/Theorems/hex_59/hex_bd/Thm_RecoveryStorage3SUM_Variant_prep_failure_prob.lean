-- Prove2me | Theorems.hex_59.hex_bd.Thm_RecoveryStorage3SUM_Variant_prep_failure_prob
-- name    : RecoveryStorage3SUM.Variant.prep_failure_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:43.057181+00:00
-- url     : https://prove2.me/theorems/59bd1f47-9005-4e76-bc55-b62336ec76fb
-- title:
--   The rational-$\varepsilon$ structure fails with probability at most $(n+2)^{-d}$
-- statement:
--   Fix $\varepsilon=a/c\in[0,1/2]$, polynomial bounds $H\ge1,\kappa$, and $d>0$. There are constants of the construction (repetition counts $c_K,c_J,c_A$, a Fiat–Naor exponent $D\ge1$ and a threshold $n_0$) such that for every legal input $(A,B)$ of size $n$, the stored object drawn by the preprocessing sampler answers some legal target wrongly with probability at most
--
--   $$(n+2)^{-d}.$$
--
--   This is the failure analysis of §4 and §5.2 (Corollary 4.11 and the bounds on the sample, the attempts and the inverters) for the integer parameters of the rational construction.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §4 and §5.2, pp.9–14

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler in
/-- **[pure probability; assembly]** For suitable constants, the stored object of the rational-ε
structure fails (some legal target answered wrongly) with probability at most `(n+2)^{-d}`. -/
theorem prep_failure_prob (a c : ℕ) (hc : 0 < c) (hac : 2 * a ≤ c) (H κ : ℕ) (hH : 1 ≤ H)
    (d : ℝ) (hd : 0 < d) :
    ∃ cfg : Cfg, cfg.a = a ∧ cfg.c = c ∧ 1 ≤ cfg.D ∧
      ∀ (n : ℕ) (as bs : List ℤ), LegalInput H κ n as bs →
        (prepSampler cfg as bs).prob (fun st => ¬ GoodSt cfg H κ as bs st) ≤
          ((n : ℝ) + 2) ^ (-d) := by sorry

end RecoveryStorage3SUM.Variant
