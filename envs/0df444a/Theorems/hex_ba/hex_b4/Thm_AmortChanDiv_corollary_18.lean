-- Prove2me | Theorems.hex_ba.hex_b4.Thm_AmortChanDiv_corollary_18
-- name    : AmortChanDiv.corollary_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:40.519508+00:00
-- url     : https://prove2.me/theorems/bab48347-a618-5852-b554-d8adf6e143f9
-- title:
--   Corollary 18 — $D(N\|M)\le\underline\zeta\le\overline\zeta\le D_{\max}(N\|M)$
-- statement:
--   For quantum channels $N,M$ and $\varepsilon\in(0,1)$: $D(N\|M)\le\liminf_n\zeta_n(\varepsilon,N,M)\le\limsup_n\zeta_n(\varepsilon,N,M)\le D_{\max}(N\|M)$ (135).
--
--   Differences from the source:
--   - encoding: under-/over-barred asymptotic quantities (30), (32), (34), (37)-(38) → liminf / limsup over n (atTop) in EReal; reason: these are the definitions (30)-(38)
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Corollary 18, p. 24

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences
import Definitions.hex_cd.hex_cc.Def_AmortChanDiv_Discrimination

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Corollary 18** (p. 24). For `ε ∈ (0,1)`,
`D(N‖M) ≤ liminf_n ζ_n(ε,N,M) ≤ limsup_n ζ_n(ε,N,M) ≤ D_max(N‖M)` (135). -/
theorem corollary_18 [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    chanD relEntF N M ≤ liminf (fun n => zetaN ε n N M) atTop ∧
    liminf (fun n => zetaN ε n N M) atTop ≤ limsup (fun n => zetaN ε n N M) atTop ∧
    limsup (fun n => zetaN ε n N M) atTop ≤ chanD dmaxF N M := by sorry

end AmortChanDiv
