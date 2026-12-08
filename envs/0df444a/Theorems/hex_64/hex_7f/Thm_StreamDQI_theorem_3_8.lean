-- Prove2me | Theorems.hex_64.hex_7f.Thm_StreamDQI_theorem_3_8
-- name    : StreamDQI.theorem_3_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:10.887436+00:00
-- url     : https://prove2.me/theorems/647ff5be-37b1-58c0-897e-249953a7f6fc
-- title:
--   Theorem 3.8 (p. 16): Hermite codes are list-recoverable with T = q^{1+ℓκ(α)}(ℓ log q)^{−O_α(ℓ)} and log L = O(q/log³ q)
-- statement:
--   Let $K=\ell(q-1)/2$. There is an absolute $C>0$ such that for every $\alpha\in(3/4,1]$ there are $B_\alpha>0$ and $q_\alpha$ such that for every integer $\ell\ge1$ and prime $q\ge q_\alpha$, $C_H$ evaluated at $\mathbb F_q^\times$ is $(\zeta,T,L)$-list-recoverable with $\zeta=2\alpha-1-10/\ln q$, $T=q^{1+\ell\kappa(\alpha)}(\ell\log_2q)^{-B_\alpha\ell}$ and $L=\lceil2^{Cq/\log_2^3q}\rceil$.
--
--   Differences from the source:
--   - reading: T = q^{1+ℓκ(α)}·(ℓ log q)^{−O_α(ℓ)} and log L = O(q/log³ q), with ζ using ln q → log read as log₂ (Section 1.1) in T and L, ln kept in ζ as printed; O_α(ℓ) as B_α·ℓ with B_α > 0 depending on α; log L = O(·) as L = ⌈2^{Cq/log₂³q}⌉ with an absolute C; reason: Section 1.1 fixes log = log₂ and absolute O-constants; the proof (Step 1, p. 37) uses (ℓ ln q)^{B_α ℓ}, and the change of base is absorbed into B_α
-- source:
--   arXiv:2610.01902v2, Theorem 3.8, p. 16

import Mathlib
import Definitions.hex_80.hex_88.Def_StreamDQI_Hermite
import Definitions.hex_f4.hex_67.Def_StreamDQI_Protocols

set_option autoImplicit false

namespace StreamDQI

/-- **Theorem 3.8** (arXiv:2610.01902v2, p. 16). Let `K = ℓ(q − 1)/2`. There is an absolute
`C > 0` such that for every `α ∈ (3/4, 1]` there are `B_α > 0` and `q_α` such that for every
integer `ℓ ≥ 1` and every prime `q ≥ q_α`, the Hermite code `C_H` evaluated at `𝔽_q^×` is
`(ζ, T, L)`-list-recoverable with `ζ = 2α − 1 − 10/ln q`,
`T = q^{1+ℓκ(α)} (ℓ log₂ q)^{−B_α ℓ}` and `L = ⌈2^{C q / log₂³ q}⌉` (so `log L = O(q/log³ q)`). -/
theorem theorem_3_8 : ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 3 / 4 < α → α ≤ 1 →
    ∃ B : ℝ, 0 < B ∧ ∃ q₀ : ℕ, ∀ (ℓ q : ℕ) [Fact q.Prime], 1 ≤ ℓ → q₀ ≤ q →
      IsListRecoverable (hermiteCode (ℓ := ℓ) (Kdim q ℓ) (evalPt q)) (zetaOf α q)
        ((q : ℝ) ^ (1 + (ℓ : ℝ) * kappa α) * ((ℓ : ℝ) * Real.logb 2 q) ^ (-(B * ℓ)))
        ⌈(2 : ℝ) ^ (C * q / Real.logb 2 q ^ 3)⌉₊ := by sorry

end StreamDQI
