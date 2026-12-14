-- Prove2me | Theorems.hex_6a.hex_05.Thm_RenyiGapFreeGirth_display_66
-- name    : RenyiGapFreeGirth.display_66
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:51.546753+00:00
-- url     : https://prove2.me/theorems/6a05906f-bd92-536d-9b7d-617d886d4c5d
-- title:
--   Display (66): $H_1(v_{\gamma,K})=2\log K-(\log K)/K-\frac{\gamma-1}\gamma\log2$
-- statement:
--   For all integers $k\ge1$, $\gamma\ge2$ and $K=2\gamma k$, the von Neumann (Shannon) entropy of the Bell profile (60) is $H_1(v_{\gamma,K})=2\log K-\frac{\log K}K-\frac{\gamma-1}\gamma\log2$ (66).
--
--   Differences from the source: none.
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Display (66), von Neumann entropy of v_{γ,K} (p. 16), p. 16

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Display (66)**, arXiv:2610.06533v1, p. 16. At the von Neumann order,
`H₁(v_{γ,K}) = 2 log K − (log K)/K − ((γ − 1)/γ) log 2`, for all integers `k ≥ 1`, `γ ≥ 2`,
`K = 2γk`. -/
theorem display_66 (k γ : ℕ) (hk : 1 ≤ k) (hγ : 2 ≤ γ) :
    renyiVec ((1 : ℝ) : WithTop ℝ) (vProf k γ) =
      2 * Real.log (Kof k γ) - Real.log (Kof k γ) / (Kof k γ)
        - ((γ : ℝ) - 1) / γ * Real.log 2 := by sorry

end RenyiGapFreeGirth
