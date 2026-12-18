-- Prove2me | Theorems.hex_60.hex_b2.Thm_BoundedRandDistortion_theorem_3_4_small_support_stable
-- name    : BoundedRandDistortion.theorem_3_4_small_support_stable
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:16.812183+00:00
-- url     : https://prove2.me/theorems/60b28536-ba4b-5391-b197-e170dd96e62c
-- title:
--   Theorem 3.4 — small-support $\varepsilon$-RepApx Stable $k$-Lotteries exist
-- statement:
--   For every $\varepsilon\in(0,1)$ and integer $k\ge1$, with $q=\lceil\frac\pi2k^2\varepsilon^{-2}\rceil$, in every election and for every Stable $k$-Lottery $D$: the uniform distribution over $q$ independent draws from $D$ is an $\varepsilon$-RepApx Stable $k$-Lottery with positive probability, and, for every $\gamma>0$, a $(1+\gamma)\varepsilon$-RepApx Stable $k$-Lottery with probability at least $\gamma/(1+\gamma)$.
--
--   Differences from the source:
--   - reading: k ∈ ℕ → 1 ≤ k; reason: Stable k-Lotteries are defined for k ∈ ℕ+ (Definition 2.14); k = 0 gives q = 0 and no empirical distribution
--   - encoding: probability over the samples → ∑_{c ∈ C^q} ∏_i D(c_i) over the sequences whose empirical lottery has the property; reason: the law of q independent draws on the finite set C^q
-- source:
--   arXiv:2602.08871v2, Theorem 3.4, p. 14 (PDF 16)

import Definitions.hex_7f.hex_39.Def_BoundedRandDistortion_IsRepApxStableKLottery
import Definitions.hex_c2.hex_33.Def_BoundedRandDistortion_sampleProb

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Theorem 3.4 (PDF p. 16). For `ε ∈ (0,1)`, `k ≥ 1` and `q = ⌈(π/2) k² ε⁻²⌉`, in every election
and for every Stable `k`-Lottery `D`, `q`-Empirical Stable `k`-Lotteries Sampling from `D` outputs
an `ε`-RepApx Stable `k`-Lottery with positive probability, and, for every `γ > 0`, a
`(1+γ)ε`-RepApx Stable `k`-Lottery with probability at least `γ/(1+γ)`. -/
theorem theorem_3_4_small_support_stable (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (k : ℕ) (hk : 1 ≤ k) {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (D : C → ℝ) (hD : IsStableKLottery E k D) :
    0 < sampleProb D ⌈Real.pi / 2 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2⌉₊ (IsRepApxStableKLottery E k ε) ∧
      ∀ γ : ℝ, 0 < γ →
        γ / (1 + γ) ≤ sampleProb D ⌈Real.pi / 2 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2⌉₊
          (IsRepApxStableKLottery E k ((1 + γ) * ε)) := by sorry

end BoundedRandDistortion
