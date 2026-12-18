-- Prove2me | Theorems.hex_c1.hex_74.Thm_IncentInfoAcq_cutoff_truthful
-- name    : IncentInfoAcq.cutoff_truthful
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:06.731607+00:00
-- url     : https://prove2.me/theorems/c174153f-b564-5212-b832-a617674fdb6e
-- title:
--   Cutoff transfers induce truthful reports (Section 4) — $b=0$ is optimal at every precision and $E(\lambda;d)=2\Phi(\lambda d)-1$
-- statement:
--   Cutoff transfers are symmetric and single-peaked, so they induce truthful reports: for every cutoff $d \ge 0$ and precision $\lambda \ge 0$, the zero report displacement is an optimal report under the cutoff transfer, and $E(\lambda; d) = 2\Phi(\lambda d) - 1$.
--
--   Differences from the source:
--   - reading: cutoff transfers 'have the additional desirable property of inducing truthful reports' → the zero report displacement is optimal at every precision λ ≥ 0, and E(λ; d) = 2Φ(λd) − 1; reason: p. 60: 'a centered interval has weakly greater probability than any other interval of the same length. Thus the cutoff induces truthful reporting at every precision, and E(µ; t*) = G(µd*)'
--   - encoding: E(λ; t) = max_a ∫ t(θ′ − a) φ(θ′; s, λ) dθ′, E(0; t) = 0 (p. 10, footnote 12) → E ϕ λ t: supremum over report displacements b = a − s of ∫ t(x − b) φ(x; 0, λ) dx (a set in [0, 1]), 0 for λ ≤ 0; reason: the value does not depend on s (footnote 14) and the maximum is attained (Lemma 5), so it is the supremum
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Section 4, p. 13; p. 60

import Mathlib
import Definitions.hex_df.hex_cb.Def_IncentInfoAcq_ExpectedTransfer

namespace IncentInfoAcq

/-- **Cutoff transfers induce truthful reports** (arXiv:2410.13978v5, Section 4, p. 13; argument
p. 60). For every cutoff `d ≥ 0` and precision `λ ≥ 0`, reporting the signal (`b = 0`) is an optimal
report under the cutoff transfer, and `E(λ; d) = 2Φ(λd) − 1`. -/
theorem cutoff_truthful (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (d lam : ℝ) (hd : 0 ≤ d)
    (hlam : 0 ≤ lam) :
    IsTruthful ϕ lam (cutoff d) ∧ E ϕ lam (cutoff d) = 2 * cdf ϕ (lam * d) - 1 := by sorry

end IncentInfoAcq
