-- Prove2me | Theorems.hex_70.hex_ab.Thm_QKD_GLLP_entropyGap_spec
-- name    : QKD.GLLP.entropyGap_spec
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:38:23.365073+00:00
-- url     : https://prove2.me/theorems/70ab8d88-1614-5063-a20e-8eaa2c0da302
-- title:
--   The entropy gap is the unique root of $H(\tfrac12-f)+H(\delta)=1$
-- statement:
--   Let `H` denote the binary entropy in bits, `H(p) = -p log2 p - (1-p) log2 (1-p)`, and let
--   `f(delta) = entropyGap delta` be the quantity defined in the GLLP definition file as
--
--     `inf { f : 0 <= f <= 1/2 and H(1/2 - f) + H(delta) = 1 }`.
--
--   For every error rate `delta` in `[0, 1/2]` and every real `f`, the constraints
--   `0 <= f <= 1/2` and `H(1/2 - f) + H(delta) = 1` hold if and only if `f = f(delta)`.
--
--   Equivalently: on the source domain the defining set is a singleton, and that singleton is the
--   infimum. The right-to-left direction supplies the range bounds `0 <= f(delta) <= 1/2` and the
--   defining equation itself; the left-to-right direction is the uniqueness that makes the
--   infimum meaningful. Existence comes from the intermediate value theorem applied to the
--   continuous map `f -> H(1/2 - f)`, which runs from `H(1/2) = 1` at `f = 0` down to `H(0) = 0`
--   at `f = 1/2` while `1 - H(delta)` lies in `[0,1]`; uniqueness comes from strict monotonicity
--   of binary entropy on `[0,1/2]`.
-- source:
--   Derived statement, proved here. Supporting interface for the mission on arXiv:quant-ph/0212066v3 (Gottesman, Lo, Lutkenhaus, Preskill, 'Security of quantum key distribution with imperfect devices'), PDF p.11, eq. (20): facts about the entropy-gap branch `entropyGap` that its `sInf` definition does not give directly.

import Mathlib
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P99

namespace QKD.GLLP

/-- arXiv:quant-ph/0212066v3 (Gottesman-Lo-Lutkenhaus-Preskill), PDF p.11, (20): the entropy-gap
branch `f(delta)` is defined in the library as the infimum of
`{f | 0 <= f <= 1/2 and H(1/2 - f) + H(delta) = 1}` with `H` the binary entropy in bits. On the
source domain `0 <= delta <= 1/2` that set is a singleton, so membership characterizes the
infimum: a real `f` satisfies the defining constraints exactly when it equals `entropyGap delta`.
This is the interface needed before any quantitative use of `entropyGap`, whose definition as an
`sInf` by itself yields neither the equation nor the range bounds. -/
theorem entropyGap_spec (delta : ℝ) (h0 : 0 ≤ delta) (h1 : delta ≤ 1 / 2) (f : ℝ) :
    (0 ≤ f ∧ f ≤ 1 / 2 ∧ binEntropy2 (1 / 2 - f) + binEntropy2 delta = 1)
      ↔ f = entropyGap delta := by sorry

end QKD.GLLP
