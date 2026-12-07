-- Prove2me | Theorems.hex_75.hex_2d.Thm_RandQLDPCGV_corollary_3_6
-- name    : RandQLDPCGV.corollary_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:51.506049+00:00
-- url     : https://prove2.me/theorems/752d9dfa-46e8-5723-b004-70faaadcface
-- title:
--   Corollary 3.6 — erasure-channel capacity with QLDPC codes
-- statement:
--   Let $0\le\kappa<1/2$ and $\varepsilon>0$. There are a check-weight bound $w$, a block size $m\ge1$, $n_0$ and $c>0$ such that for every $n\ge n_0$ there is a $p$-ary stabilizer code $L$ on $N=mn$ qudits with checks of weight at most $w$, rate
--   $$R>1-2\kappa-\varepsilon,$$
--   whose decoding error on the $p$-ary quantum erasure channel with erasure probability $\kappa$ is at most $e^{-cN}$.
--
--   Bennett, DiVincenzo and Smolin showed the erasure capacity is $1-2\kappa$; this corollary approaches it with QLDPC codes.
--
--   Differences from the source:
--   - reading: "for every large enough N" → N = mn for a fixed block size m and every n ≥ n_0; reason: the codes come from Theorem 3.1, whose blocklengths are multiples of m
--   - reading: "decoding error exp(−Ω_ε(n))" → ∃ c > 0 (depending on p, κ, ε) with error ≤ e^{−cN}; reason: n is a typo for N; with m fixed the two are equivalent
--   - reading: κ < 1/2 → 0 ≤ κ < 1/2; reason: κ is a probability
--   - encoding: "can decode the erasures" → E is correctable iff no v ∈ L^⊥ \ L is supported in E; decoding error = Pr_E[E not correctable]; reason: the criterion stated in the proof (PDF 14)
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Corollary 3.6, p. 12 (PDF 14)

import Mathlib
import Definitions.hex_23.hex_8e.Def_RandQLDPCGV_Channels

namespace RandQLDPCGV

/-- Corollary 3.6 (arXiv:2610.02648v1, p. 12): for `0 ≤ κ < 1/2` and `ε > 0` there are a check-weight
bound `w`, a block size `m` and `c > 0` such that for every large `n` there is a `p`-ary stabilizer code
on `N = mn` qudits with checks of weight at most `w` and rate `> 1 − 2κ − ε` whose decoding error on
the erasure channel with erasure probability `κ` is at most `exp(−c N)`. -/
theorem corollary_3_6 {p : ℕ} [Fact p.Prime] (κ ε : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1 / 2)
    (hε : 0 < ε) :
    ∃ w m n₀ : ℕ, 1 ≤ m ∧ ∃ c > 0, ∀ n ≥ n₀,
      ∃ L : Submodule (ZMod p) (QV p (Fin n × Fin m)), IsIsotropic L ∧
        (1 - 2 * κ - ε) * (m * n) < (m * n : ℝ) - Module.finrank (ZMod p) L ∧
        HasChecksOfWeight wt L w ∧
        erasureFailProb L κ ≤ Real.exp (-c * (m * n)) := by sorry

end RandQLDPCGV
