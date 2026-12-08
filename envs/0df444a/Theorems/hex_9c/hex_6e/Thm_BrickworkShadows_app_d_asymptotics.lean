-- Prove2me | Theorems.hex_9c.hex_6e.Thm_BrickworkShadows_app_d_asymptotics
-- name    : BrickworkShadows.app_d_asymptotics
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:14.306872+00:00
-- url     : https://prove2.me/theorems/9c6ede0f-42d3-5fc1-9e2f-9b9a9b934efa
-- title:
--   App. D — $1/\Sigma_{ob}(n)\sim c^{-1}a^{-n}$, $1/\Sigma_{pb}(n)\sim a^{-n}$ (relative error $<10^{-2}$ for $n\ge6$), $\Sigma_{pb}/\Sigma_{ob}\to c^{-1}\approx0.44$
-- statement:
--   Along even $n\to\infty$: $1/\Sigma_{ob}(n)\sim c^{-1}a^{-n}$ and $1/\Sigma_{pb}(n)\sim a^{-n}$; for every even $n\ge6$ the relative error of $1/\Sigma_{pb}(n)\approx a^{-n}$, $|a^{-n}-1/\Sigma_{pb}(n)|/(1/\Sigma_{pb}(n))=|\Sigma_{pb}(n)/a^n-1|$, is below $10^{-2}$; and $\Sigma_{pb}(n)/\Sigma_{ob}(n)\to c^{-1}$ with $0.435\le c^{-1}<0.445$ ("$c^{-1}\approx0.44$").
--
--   Differences from the source:
--   - reading: "the relative error of the asymptotic approximation is smaller than 10^{−2} for n ≥ 6" → for the periodic approximation 1/Σ_pb(n) ≈ a^{−n}: |Σ_pb(2M)/a^{2M} − 1| < 1/100 for M ≥ 3; reason: the sentence follows "1/Σ_pb(n) asymptotically becomes a^{−n}"; the open analogue c^{−1}a^{−n} has relative error 0.0142 at n = 6 and is below 10^{−2} only from n = 8
--   - reading: c^{−1} ≈ 0.44; "goes to c^{−1}a^{−n} ≈ 0.44 · 2.1^n" → 0.435 ≤ 1/c < 0.445 (c^{−1} = 0.44231); the asymptotic equivalences as Tendsto of the ratios to 1 along n = 2M; reason: ≈ read as rounding to two decimals; the rounded 0.44 · 2.1^n (a^{−1} = 2.094) is carried by the first limit
-- source:
--   arXiv:2211.09835v2, App. D, p. 24

import Mathlib
import Definitions.hex_47.hex_de.Def_BrickworkShadows_ClosedForms

open Filter Topology

namespace BrickworkShadows

/-- arXiv:2211.09835v2, App. D, p. 24 (text after Eq. (77)): along even `n = 2M → ∞`,
`1/Σ_ob(n) ~ c^{−1} a^{−n}` and `1/Σ_pb(n) ~ a^{−n}`; the relative error of the approximation
`1/Σ_pb(n) ≈ a^{−n}`, namely `|a^{−n} − 1/Σ_pb(n)| / (1/Σ_pb(n)) = |Σ_pb(n)/a^n − 1|`, is smaller
than `10^{−2}` for every even `n ≥ 6`; and the periodic and open frame elements differ asymptotically
by the factor `c^{−1} ≈ 0.44`: `Σ_pb(n)/Σ_ob(n) → c^{−1}`, with `0.435 ≤ c^{−1} < 0.445`. -/
theorem app_d_asymptotics :
    Tendsto (fun M : ℕ => constC * constA ^ (2 * M) / sigmaOB (2 * M)) atTop (𝓝 1) ∧
    Tendsto (fun M : ℕ => constA ^ (2 * M) / sigmaPB (2 * M)) atTop (𝓝 1) ∧
    (∀ M : ℕ, 3 ≤ M →
      0 < sigmaPB (2 * M) ∧ |sigmaPB (2 * M) / constA ^ (2 * M) - 1| < 1 / 100) ∧
    Tendsto (fun M : ℕ => sigmaPB (2 * M) / sigmaOB (2 * M)) atTop (𝓝 (1 / constC)) ∧
    0.435 ≤ 1 / constC ∧ 1 / constC < 0.445 := by sorry

end BrickworkShadows
