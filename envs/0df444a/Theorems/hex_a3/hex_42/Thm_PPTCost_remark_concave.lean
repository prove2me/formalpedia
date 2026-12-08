-- Prove2me | Theorems.hex_a3.hex_42.Thm_PPTCost_remark_concave
-- name    : PPTCost.remark_concave
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:36.522493+00:00
-- url     : https://prove2.me/theorems/a3426d66-60a4-5077-99d2-b6f563965ca9
-- title:
--   Remark (corrected: concave on $p\in[1/2,1]$ and on $p\in[0,1/2]$) — $E_{ppt}$ is concave on the entangled and on the PPT Werner states
-- statement:
--   For every $d\ge2$, the PPT-entanglement cost for exact preparation of the Werner states $\rho_p=p\sigma_a+(1-p)\sigma_s$ on $\mathbb C^d\otimes\mathbb C^d$ exists as a limit of the exact-preparation rates for every $p\in[0,1]$, and
--   $$p\ \longmapsto\ E_{ppt}(\rho_p)$$
--   is concave on the entangled Werner states $p\in[1/2,1]$ and on the PPT Werner states $p\in[0,1/2]$. (It equals $\log_2\frac{4p+d-2}{d}$ on $[1/2,1]$ and $0$ for $p\le1/2$, so it is not concave on all of $[0,1]$: concavity fails only across $p=1/2$.)
--
--   Differences from the source:
--   - correction: the PPT-cost for exact preparation is a concave function on Werner states → for every d ≥ 2, p ↦ E_ppt(ρ_p) is concave on p ∈ [1/2, 1] and on p ∈ [0, 1/2]; reason: false on [0, 1]: E_ppt(ρ_p) = 0 for p ≤ 1/2 (PPT states) and log₂((4p + d − 2)/d) > 0 for p > 1/2, so at p = 1/2 = (0.4 + 0.6)/2 the value 0 is below the average of 0 and log₂((d + 0.4)/d); Fig. 1 plots p ∈ [0.5, 1], where the claim holds; every failure of concavity straddles p = 1/2, so the claim is kept on each side (see DISPROOF.md)
--   - encoding: E_ppt(ρ_p) as a function of p → the rates converge for each p ∈ [0, 1] to f(p) and f is concave on [1/2, 1] and on [0, 1/2]; reason: E_ppt is defined as the limit of the rates
--   - reading: PPT-operations: maps sending PPT states to PPT states (p. 1); CPTP with Γ∘Ψ∘Γ positive (proof, p. 2) → CPTP maps Ψ with Γ∘Ψ∘Γ completely positive (published IsCPPTChannel); reason: the paper follows Rains [12], whose PPT-operations are this class; it is the class of the proof's map
--   - reading: exact preparation inf_Ψ tr|ρ^{⊗n} − Ψ(Φ(2^{r_n n}))| = 0 → some PPT-operation Ψ with Ψ(Φ(K)) = ρ^{⊗n}, K ≥ 1 an integer and r_n = log₂K / n; reason: the PPT-operations from C^K ⊗ C^K form a compact set, so the infimum is attained; Φ(K) needs an integer K
--   - encoding: Werner states (qutrits in Fig. 1) → every d ≥ 2; reason: the denominator d(d−1) of ρ_p vanishes at d = 1; the remark speaks of Werner states without fixing d
-- source:
--   K. Audenaert, M. B. Plenio, J. Eisert, The entanglement cost under operations preserving the positivity of partial transpose, arXiv:quant-ph/0207146v1, Remark: E_ppt is concave on Werner states (p. 3, Fig. 1), p. 3 and Fig. 1, p. 4 (PDF pp. 3–4)

import Mathlib
import Definitions.hex_61.hex_88.Def_QAlgorithms_Papers_Independent_Extend50_P16
import Definitions.hex_d1.hex_76.Def_PPTCost_Werner

open Filter Topology
open QAlgorithms.Papers.Independent.Extend50.P16 (costRate)

namespace PPTCost

/-- **Remark (arXiv:quant-ph/0207146v1, p. 3 and Fig. 1), corrected.** For every `d ≥ 2`, the
PPT-cost for exact preparation of the Werner states `ρ_p = p σ_a + (1 − p) σ_s` exists as a limit
`f p` for every `p ∈ [0, 1]`, and `f` is concave on the entangled Werner states `p ∈ [1/2, 1]` and
on the PPT Werner states `p ∈ [0, 1/2]`. (On all of `[0, 1]` it is not concave: it vanishes for
`p ≤ 1/2` and is positive for `p > 1/2`, so concavity fails across `p = 1/2`.) -/
theorem remark_concave (d : ℕ) (hd : 2 ≤ d) :
    ∃ f : ℝ → ℝ,
      (∀ p ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (costRate (wernerState d p)) atTop (𝓝 ((f p : ℝ) : EReal))) ∧
      ConcaveOn ℝ (Set.Icc (1 / 2 : ℝ) 1) f ∧
      ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) f := by sorry

end PPTCost
