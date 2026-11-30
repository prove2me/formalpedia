-- Prove2me | Theorems.hex_49.hex_5c.Thm_RecoveryStorage3SUM_Variant_support
-- name    : RecoveryStorage3SUM.Variant.support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:42.425152+00:00
-- url     : https://prove2.me/theorems/495ca371-c4a0-48a8-8ab4-a251081041a4
-- title:
--   Every preprocessing outcome is well formed
-- statement:
--   For every coin sequence, the object returned by the preprocessing sampler is well formed: in brute-force mode $n\le n_0$; otherwise the sample $R$ is a duplicate-free list of $s$ elements of $A$, every run is an attempt that passed the load check (its prime lies in $[R_p,2R_p)$ and its partitions are balanced), and every Fiat–Naor coin value is below the corresponding modulus.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1, p.7

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler in
/-- **[pure, Sampler support]** Every outcome of the preprocessing sampler is well formed. -/
theorem support (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (as bs : List ℤ)
    (has : as.Nodup) (ω : Coins) :
    WFStored cfg as bs ((prepSampler cfg as bs).run ω 0).1 := by sorry

end RecoveryStorage3SUM.Variant
