-- Prove2me | Theorems.hex_97.hex_d9.Thm_StabPolytopeMagic_k_lt_d
-- name    : StabPolytopeMagic.k_lt_d
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:56.993386+00:00
-- url     : https://prove2.me/theorems/97d952bf-ce46-52e0-acc7-54cb469cf3fd
-- title:
--   Regime $k<d$ (proof of Theorem 3) — a random induced state with $k<d$ is magic almost surely
-- statement:
--   Let $n\ge1$, $d=2^n$ and $1\le k<d$. Then $\Pr_{\rho\sim\pi_{d,k}}[\rho\in\mathrm{STAB}_n]=0$.
--
--   Differences from the source: none.
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Regime k < d (proof of Theorem 3), p. 9

import Definitions.hex_bc.hex_80.Def_StabPolytopeMagic_Typicality

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Regime `k < d` (proof of Theorem 3), arXiv:2609.03944v3, p. 9. If `k < d` then
`Pr_{ρ∼π_{d,k}}[ρ ∈ STAB_n] = 0`. -/
theorem k_lt_d (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkd : k < 2 ^ n) :
    inducedMeasure (QAlgorithms.Qubits n) k (STAB n) = 0 := by sorry

end StabPolytopeMagic
