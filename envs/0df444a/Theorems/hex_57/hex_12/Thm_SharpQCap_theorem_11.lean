-- Prove2me | Theorems.hex_57.hex_12.Thm_SharpQCap_theorem_11
-- name    : SharpQCap.theorem_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:25.994582+00:00
-- url     : https://prove2.me/theorems/5712ce96-d3e6-5caa-a30a-2c7d1cc64eb8
-- title:
--   Theorem 11 — $Q_{\exp}^{(\dagger)}(\Omega[\eta])=Q(\Omega[\eta])=\log(d-1)$ on $[1/2,1]$; neither degradable nor antidegradable for $\eta>1/2$
-- statement:
--   For every $d\ge3$:
--
--   1. for every $\eta\in[1/2,1]$, $Q_{\exp}^{(\dagger)}(\Omega[\eta])=Q(\Omega[\eta])=\log_2(d-1)$;
--   2. for every $\eta\in(1/2,1]$, $\Omega[\eta]$ is neither degradable nor antidegradable.
--
--   Differences from the source:
--   - encoding: capacities, lim inf and lim sup as extended real numbers → EReal sSup/sInf, lim inf/lim sup of the coerced real sequences; reason: Lean convention; same values, no junk value of a real sup/inf
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Theorem 11, p. 9

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Definitions.hex_21.hex_38.Def_SharpQCap_Examples

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Theorem 11, p. 9:
"For every `d ≥ 3` and every `η ∈ [1/2, 1]`, `Q_exp(†)(Ω[η]) = Q(Ω[η]) = log(d − 1)` (55), and for
`η > 1/2` the channel is neither degradable nor antidegradable."
-/

namespace SharpQCap

/-- **Theorem 11** (a nondegradable family at its exact capacity). -/
theorem theorem_11 (d : ℕ) (hd : 3 ≤ d) :
    (∀ (η : ℝ) (h0 : 1 / 2 ≤ η) (h1 : η ≤ 1),
      Qexp (omega d η (by linarith) h1) = ((Real.logb 2 ((d : ℝ) - 1) : ℝ) : EReal) ∧
        Qcap (omega d η (by linarith) h1) = ((Real.logb 2 ((d : ℝ) - 1) : ℝ) : EReal)) ∧
    (∀ (η : ℝ) (h0 : 1 / 2 < η) (h1 : η ≤ 1),
      ¬ IsDegradable (omega d η (by linarith) h1) ∧
        ¬ IsAntidegradable (omega d η (by linarith) h1)) := by sorry

end SharpQCap
