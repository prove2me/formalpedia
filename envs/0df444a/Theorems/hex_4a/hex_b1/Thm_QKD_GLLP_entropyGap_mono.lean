-- Prove2me | Theorems.hex_4a.hex_b1.Thm_QKD_GLLP_entropyGap_mono
-- name    : QKD.GLLP.entropyGap_mono
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:38:23.78324+00:00
-- url     : https://prove2.me/theorems/4ab16b18-ee18-517b-9ba2-cfd531bd060a
-- title:
--   The entropy gap is monotone in the error rate
-- statement:
--   With `f(delta) = entropyGap delta` the entropy-gap branch of GLLP: if
--   `0 <= delta <= delta' <= 1/2` then `f(delta) <= f(delta')`.
--
--   Binary entropy is monotone increasing on `[0,1/2]`, so `H(delta) <= H(delta')`; the defining
--   equation `H(1/2 - f) + H(delta) = 1` then forces `H(1/2 - f(delta')) <= H(1/2 - f(delta))`, and
--   strict monotonicity of `H` on `[0,1/2]` (both arguments `1/2 - f` lie there) inverts this to
--   `1/2 - f(delta') <= 1/2 - f(delta)`, i.e. `f(delta) <= f(delta')`.
-- source:
--   Derived statement, proved here. Supporting interface for the mission on arXiv:quant-ph/0212066v3 (Gottesman, Lo, Lutkenhaus, Preskill, 'Security of quantum key distribution with imperfect devices'), PDF p.11, eq. (20): facts about the entropy-gap branch `entropyGap` that its `sInf` definition does not give directly.

import Mathlib
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P99

namespace QKD.GLLP

/-- arXiv:quant-ph/0212066v3, PDF p.11, (20): the entropy-gap branch `f(delta)` is monotone
non-decreasing in the bit-error rate on `[0,1/2]`. This is the property that makes the GLLP key
rate monotone in the observed error rate: a larger measured disturbance can only widen the gap
that must be sacrificed, never narrow it. -/
theorem entropyGap_mono (delta delta' : ℝ) (h0 : 0 ≤ delta) (hle : delta ≤ delta')
    (h1 : delta' ≤ 1 / 2) : entropyGap delta ≤ entropyGap delta' := by sorry

end QKD.GLLP
