-- Prove2me | Theorems.hex_68.hex_6d.Thm_BoundInfo_sec_I_4
-- name    : BoundInfo.sec_I_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:10.083252+00:00
-- url     : https://prove2.me/theorems/686d40b1-314e-5c6d-88c0-920562723949
-- title:
--   Sec. I.4: the two-copy coset filter — GGK iff $q(\alpha)>0$, root $\alpha_2=3.917737700\ldots$, $S>0$ on $(\alpha_2,5]$
-- statement:
--   With $L=\{00,12,21\}\subseteq\mathbb F_3^2$, $e=(0,1)$, $A_1=L$, $A_2=B_1=L+e$, $B_2=L+2e$ (I.11)-(I.12): for every $2\le\alpha\le5$ the strict GGK inequality on two copies of the Table II source holds iff $q(\alpha)=\alpha^4-9\alpha^3+46\alpha^2-92\alpha-40>0$ ((I.18)-(I.19)). $q$ is strictly increasing on $[3,5]$, $q(3)=-64$, $q(4)=8$, and $q$ has exactly one root $\alpha_2$ in $[3,5]$, with $3.917737700\le\alpha_2<3.917737701$ (I.20); the source has $S(X;Y\|Z)>0$ for every $\alpha_2<\alpha\le5$. At $\alpha=4$: $\sqrt{3(16+4)\cdot3(4+8)}=12\sqrt{15}<48=12\alpha$ (I.21).
--
--   Differences from the source:
--   - encoding: α₂ = 3.917737700 . . . (I.20) → 3.917737700 ≤ α₂ < 3.917737701 for the root α₂ ∈ [3, 5]; reason: the printed digits as bounds (exact value 3.9177377001577…)
--   - encoding: S(X;Y‖Z): supremum of the achievable rates over all finite-round interactive authenticated public-discussion protocols with private randomness (Appendix A, p. 8) → secretKeyRate: ⨆ in EReal over sequences of KeyProtocol (Alice speaks in even rounds, Bob in odd ones, unused rounds allowed; messages in Fin M; private randomness in Fin a, Fin b with real-valued laws; keys in Fin K with K ≥ 1), with P(K_A ≠ K_B) → 0, log₂K − H(K_A) → 0, I(K_A; Zⁿ, F) → 0 and rate liminf (1/n) log₂ K; reason: every finite-round protocol with finite message alphabets has this form, and a randomized strategy is a mixture of finitely many deterministic ones; the EReal supremum and liminf are the true ones
--   - encoding: X, Y ∈ F₃, Eve's symbol ⊥ on the diagonal and (x, y) off it → ZMod 3 and Option (ZMod 3 × ZMod 3) with none = ⊥ (the diagonal symbols some (x, x) have probability zero); reason: relabelling; zero-probability symbols change no quantity
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Sec. I.4 (two-copy coset filter), p. 16

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Sec. I.4 (two-copy coset filter), arXiv:2607.25838v2, pp. 16-17: for `L = {00, 12, 21}`,
`e = (0, 1)` and `A₁ = L`, `A₂ = B₁ = L + e`, `B₂ = L + 2e` (I.11)-(I.12), the strict GGK
inequality (I.10) on two copies of the source (I.1) is equivalent to
`q(α) = α⁴ − 9α³ + 46α² − 92α − 40 > 0` (I.18)-(I.19) for `2 ≤ α ≤ 5`; `q` is strictly increasing
on `[3, 5]` with `q(3) = −64`, `q(4) = 8`, so it has a unique root `α₂ = 3.917737700…` there (I.20);
the source has `S(X;Y‖Z) > 0` for `α₂ < α ≤ 5`; at `α = 4`,
`√(3(16+4) · 3(4+8)) = 12√15 < 48 = 12α` (I.21). -/
theorem sec_I_4 :
    (∀ α : ℝ, 2 ≤ α → α ≤ 5 →
      (GGKInequality (horSource α) 2 twoCopyL (twoCopyShift 1) (twoCopyShift 1) (twoCopyShift 2)
        ↔ 0 < ggkQuartic α)) ∧
    StrictMonoOn ggkQuartic (Set.Icc 3 5) ∧
    ggkQuartic 3 = -64 ∧ ggkQuartic 4 = 8 ∧
    (∃! α₂ : ℝ, α₂ ∈ Set.Icc (3 : ℝ) 5 ∧ ggkQuartic α₂ = 0) ∧
    (∀ α₂ : ℝ, α₂ ∈ Set.Icc (3 : ℝ) 5 → ggkQuartic α₂ = 0 →
      (3917737700 / 1000000000 : ℝ) ≤ α₂ ∧ α₂ < 3917737701 / 1000000000 ∧
      ∀ α : ℝ, α₂ < α → α ≤ 5 → 0 < secretKeyRate (horSource α)) ∧
    Real.sqrt (3 * (16 + 4) * (3 * (4 + 8))) = 12 * Real.sqrt 15 ∧
    12 * Real.sqrt 15 < 12 * 4 := by sorry

end BoundInfo
