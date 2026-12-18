-- Prove2me | Theorems.hex_55.hex_5c.Thm_ThermalMPSChain_theorem_7_3
-- name    : ThermalMPSChain.theorem_7_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:09.582669+00:00
-- url     : https://prove2.me/theorems/555c09ae-b374-5c30-ae36-cd336ab42439
-- title:
--   Theorem 7.3 — Σ_ℓ C^ℓ P_{t,ℓ} ≤ t!(α_η(K−1)/log(t/C^{K−1}+1/2))^t for t ≥ ηC^{K−1}
-- statement:
--   On the $n$-vertex $K$-uniform hypergraph on the line ($K\ge2$), for every real $C\ge1$, every real $\eta\ge2$ and every size $t\ge\eta C^{K-1}$,
--   $$\sum_{\ell=0}^nC^\ell P_{t,\ell}\le t!\left(\frac{\alpha_\eta(K-1)}{\log(t/C^{K-1}+\tfrac12)}\right)^t,\qquad\alpha_\eta=\frac{e^{1/\log\eta}\log(\eta+\frac12)}{\log\eta-\log\log\eta},$$
--   with natural logarithms and $P_{t,\ell}=P^{(K)}_{t,\ell}$ the number of valid growth sets with $t$ edges and union $[\ell]$ (Definition 7.1).
--
--   Differences from the source: none.
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Theorem 7.3, p. 18 (PDF p. 20)

import Mathlib
import Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Theorem 7.3 (Bound on weighted partial sums of numbers of valid growth sets).**
arXiv:2602.13386v2, Theorem 7.3, pp. 18-19.

On the `n`-vertex `K`-uniform hypergraph on the line (`K ≥ 2`), for every real `C ≥ 1`, every real
`η ≥ 2` and every size `t` with `t ≥ η C^{K-1}`,
`∑_{ℓ=0}^n C^ℓ P_{t,ℓ} ≤ t! (α_η (K - 1) / log(t / C^{K-1} + 1/2))^t`, where
`α_η = e^{1/log η} log(η + 1/2) / (log η - log log η)` (natural logarithms). -/
theorem theorem_7_3 (n K : ℕ) (hK : 2 ≤ K) (C η : ℝ) (hC : 1 ≤ C) (hη : 2 ≤ η) (t : ℕ)
    (ht : η * C ^ (K - 1) ≤ (t : ℝ)) :
    ∑ ℓ ∈ Finset.range (n + 1), C ^ ℓ * (growthCount K n t ℓ : ℝ) ≤
      (t ! : ℝ) *
        ((Real.exp (1 / Real.log η) * Real.log (η + 1 / 2) /
              (Real.log η - Real.log (Real.log η))) * ((K : ℝ) - 1) /
            Real.log ((t : ℝ) / C ^ (K - 1) + 1 / 2)) ^ t := by sorry

end ThermalMPSChain
