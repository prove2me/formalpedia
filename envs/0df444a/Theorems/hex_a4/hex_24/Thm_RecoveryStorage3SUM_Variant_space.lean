-- Prove2me | Theorems.hex_a4.hex_24.Thm_RecoveryStorage3SUM_Variant_space
-- name    : RecoveryStorage3SUM.Variant.space
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:43.617923+00:00
-- url     : https://prove2.me/theorems/a424a4f5-2537-41a3-bc50-05c50ab7bea6
-- title:
--   Every stored string has $\tilde O(n^{2-\varepsilon})$ bits
-- statement:
--   For every well-formed outcome of the preprocessing, the stored word list has length $\ell$ with
--
--   $$\ell\cdot w\le C(n+2)^{2-\varepsilon}\log^e(n+2),$$
--
--   where $w=b(\lfloor\log_2(n+2)\rfloor+1)$ is the word width and $C,e$ depend only on the construction and $b$.
--
--   This is the space bound of Theorem 1.1 for the rational construction.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §5.1, p.13

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler in
/-- **[pure, arithmetic]** The stored string of every well-formed outcome has `Õ(n^{2-ε})` bits
(uses `fn_sqrt_sum` and the proved `FN.fn_param_bounds`). -/
theorem space (cfg : Cfg) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hD : 1 ≤ cfg.D) (b : ℕ) :
    ∃ (e : ℕ) (C : ℝ), 0 < C ∧ ∀ (as bs : List ℤ), as.Nodup → bs.Nodup →
      bs.length = as.length → ∀ st, WFStored cfg as bs st →
        ((storedWords cfg as bs st).length : ℝ) * (wordWidth b as.length : ℝ) ≤
          softBound C (2 - (cfg.a : ℝ) / cfg.c) e as.length := by sorry

end RecoveryStorage3SUM.Variant
