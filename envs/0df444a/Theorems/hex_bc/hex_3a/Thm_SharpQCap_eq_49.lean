-- Prove2me | Theorems.hex_bc.hex_3a.Thm_SharpQCap_eq_49
-- name    : SharpQCap.eq_49
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:05.311477+00:00
-- url     : https://prove2.me/theorems/bc3a74ee-d1ff-5eba-97f9-7e0122a67b0e
-- title:
--   Eq. (49) — depolarizing channel: $Q_{\exp}^{(\dagger)}(\mathcal P_p)\le U_P(p)=\max\{1-4p,0\}$, antidegradable iff $p\ge1/4$
-- statement:
--   For $0\le p\le3/4$ and the qubit depolarizing channel $\mathcal P_p(\rho)=(1-p)\rho+\frac p3\sum_{i=1}^3\sigma_i\rho\sigma_i$:
--
--   1. $Q_{\exp}^{(\dagger)}(\mathcal P_p)\le\max\{1-4p,0\}$;
--   2. $\mathcal P_p$ is antidegradable if and only if $p\ge1/4$;
--   3. $U_P(1-p,p/3,p/3,p/3)=\max\{1-4p,0\}$ (here $\beta=4p$; at $p=0$ the identity channel is not antidegradable and $U_P=1-\beta=1$).
--
--   Differences from the source:
--   - reading: U_P(p) = max{1 − 4p, 0} for 0 ≤ p ≤ 3/4, with p = 0 the identity channel → clauses (i) and (iii) on all of [0, 3/4], p = 0 included; U_P is the two-case formula of (48) applied to the probability vector (1 − p, p/3, p/3, p/3); reason: (48) is printed for p₀ ≥ pᵢ > 0 while (49) asserts U_P(0) = 1 for the identity channel; extending the same two-case formula to the boundary gives 1 − β(1, 0, 0, 0) = 1 there, the page's value
--   - reading: the depolarizing channel is antidegradable precisely for p ≥ 1/4 → an iff on [0, 3/4]; reason: 'precisely' asserts both directions
--   - encoding: capacities, lim inf and lim sup as extended real numbers → EReal sSup/sInf, lim inf/lim sup of the coerced real sequences; reason: Lean convention; same values, no junk value of a real sup/inf
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Eq. (49) (depolarizing channel), p. 8

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Definitions.hex_21.hex_38.Def_SharpQCap_Examples

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Eq. (49), p. 8:
"For the depolarizing channel `P_p(ρ) = (1 − p)ρ + (p/3) ∑_{i=1}^3 σᵢρσᵢ` with `0 ≤ p ≤ 3/4` this
reduces to `U_P(p) = max{1 − 4p, 0}` (49), where `p = 0` is the identity channel and the
depolarizing channel is antidegradable precisely for `p ≥ 1/4`."

Reading: (48) states `U_P` for `p₀ ≥ pᵢ > 0`; `UP` takes the same two-case formula for every
probability vector, so clause (iii) is stated on all of `[0, 3/4]`, `p = 0` (the identity channel,
not antidegradable, `β = 0`, `U_P = 1`) included, as the page does.
-/

namespace SharpQCap

/-- **Eq. (49)** (depolarizing channel): `Q_exp(†)(P_p) ≤ max{1 − 4p, 0}` for `p ∈ [0, 3/4]`;
`P_p` is antidegradable iff `p ≥ 1/4`; and `U_P(1 − p, p/3, p/3, p/3) = max{1 − 4p, 0}`. -/
theorem eq_49 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 3 / 4) :
    Qexp (depolarizing p hp0 (by linarith)) ≤ ((max (1 - 4 * p) 0 : ℝ) : EReal) ∧
    (IsAntidegradable (depolarizing p hp0 (by linarith)) ↔ 1 / 4 ≤ p) ∧
    UP (depolVec p) (depolVec_nonneg p hp0 (by linarith)) (depolVec_sum p) =
      max (1 - 4 * p) 0 := by sorry

end SharpQCap
