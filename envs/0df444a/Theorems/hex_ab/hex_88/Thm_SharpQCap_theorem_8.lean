-- Prove2me | Theorems.hex_ab.hex_88.Thm_SharpQCap_theorem_8
-- name    : SharpQCap.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:29.161503+00:00
-- url     : https://prove2.me/theorems/ab88677f-34ce-50d9-a018-b9f2a2929c9a
-- title:
--   Theorem 8 — $Q_{\exp}^{(\dagger)}(\mathcal N)\le U_{AD}(\mathcal N)=(1-w_{AD}(\mathcal N))\log\min\{|A'|,|B|\}$
-- statement:
--   For every finite-dimensional channel $\mathcal N:A'\to B$, with $q=1-w_{AD}(\mathcal N)$,
--   $$Q_{\exp}^{(\dagger)}(\mathcal N)\le U_{AD}(\mathcal N)=q\log_2\min\{|A'|,|B|\}.$$
--
--   Differences from the source:
--   - encoding: w_AD(N) := max of (41) → w_AD(N) := sSup of the feasible weights (attainment is the milestone Eq. (41)); reason: same value: the feasible set is a nonempty subset of [0, 1] whose supremum is attained
--   - encoding: capacities, lim inf and lim sup as extended real numbers → EReal sSup/sInf, lim inf/lim sup of the coerced real sequences; reason: Lean convention; same values, no junk value of a real sup/inf
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Theorem 8, p. 7

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Definitions.hex_91.hex_87.Def_SharpQCap_AntidegradableWeight

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Theorem 8, p. 7:
"For every finite-dimensional channel `N : A′ → B`, with `q := 1 − w_AD(N)`,
`Q_exp(†)(N) ≤ U_AD(N) := q log min{|A′|, |B|}` (42)."
-/

namespace SharpQCap

open WildeQIT

/-- **Theorem 8** (antidegradable-weight bound). -/
theorem theorem_8 {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (N : QChannel A' B) : Qexp N ≤ ((UAD N : ℝ) : EReal) := by sorry

end SharpQCap
