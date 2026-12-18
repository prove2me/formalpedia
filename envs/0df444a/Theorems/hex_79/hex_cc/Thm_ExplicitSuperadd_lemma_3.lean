-- Prove2me | Theorems.hex_79.hex_cc.Thm_ExplicitSuperadd_lemma_3
-- name    : ExplicitSuperadd.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:05.46376+00:00
-- url     : https://prove2.me/theorems/79cc3d35-a0b5-5640-b2cc-577311c5e8e5
-- title:
--   Lemma 3 (Single-copy estimate): $\|\Phi(\rho)-I_k/k\|_2^2\le C^2\gamma^2/k^2$ and $H_{\min}(\Phi)\ge\log k-\log(1+C^2\gamma^2/k)$
-- statement:
--   Let $n,k\ge2$, let $U_1,\dots,U_k\in M_n$ be unitary, let $0\le H\le I_n$ and let $\Phi=\Phi^{(k)}_{n,H}$ be the channel of Eq. (24). Suppose $C>0$ and $0<\gamma<1$ satisfy
--
--   $$\|HA(W)H\|\le C\gamma\|W\|_2\qquad(26)$$
--
--   for every zero-diagonal Hermitian $W\in M_k$. Then
--
--   $$\sup_{\rho\in S_n}\Big\|\Phi(\rho)-\frac{I_k}{k}\Big\|_2^2\le\frac{C^2\gamma^2}{k^2},\qquad(27)$$
--
--   and consequently $H_{\min}(\Phi)\ge\log k-\log\big(1+\frac{C^2\gamma^2}{k}\big)$ (28). Natural logarithms.
--
--   Differences from the source:
--   - encoding: M_n, M_k (n × n and k × k complex matrices), U_1, …, U_k → matrices indexed by finite types ι, κ with n = |ι|, k = |κ|; U a family indexed by κ; reason: same objects up to relabelling the bases
--   - encoding: Tr(G²ρ) with G = (I_n − H²)^{1/2} in (24) → Tr((I_n − H²)ρ); reason: G² = I_n − H² for 0 ≤ H ≤ I_n; this is the form of Eq. (3)
--   - encoding: sup_{ρ ∈ S_n} ‖Φ(ρ) − I_k/k‖₂² ≤ C²γ²/k² → for every density matrix ρ, ‖Φ(ρ) − I_k/k‖₂² ≤ C²γ²/k²; reason: a supremum is bounded by c iff every element is
--   - encoding: Hmin(Φ) = min_{ρ ∈ S_n} H(Φ(ρ)) → sInf of the output entropies over density matrices; reason: the set is nonempty and bounded below by 0 and the minimum is attained, so inf = min
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Supplemental Material, Lemma 3, p. 1 (PDF 6)

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel

set_option autoImplicit false

namespace ExplicitSuperadd

open Matrix
open scoped ComplexOrder

/-- Lemma 3 (Single-copy estimate), arXiv:2609.26743v2, Supplement p. 1 (PDF 6).
Let `n, k ≥ 2`, let `U_1, …, U_k ∈ M_n` be unitary and `0 ≤ H ≤ I_n`, and let `Φ = Φ^{(k)}_{n,H}` be
the channel (24). Suppose `C > 0` and `0 < γ < 1` satisfy `‖H A(W) H‖ ≤ C γ ‖W‖₂` (26) for every
zero-diagonal Hermitian `W ∈ M_k`. Then `sup_{ρ ∈ S_n} ‖Φ(ρ) − I_k/k‖₂² ≤ C²γ²/k²` (27), and
consequently `Hmin(Φ) ≥ log k − log(1 + C²γ²/k)` (28). -/
theorem lemma_3 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hn : 2 ≤ Fintype.card ι) (hk : 2 ≤ Fintype.card κ)
    (U : κ → Matrix ι ι ℂ) (hU : ∀ I, U I ∈ Matrix.unitaryGroup ι ℂ)
    (H : Matrix ι ι ℂ) (hH0 : H.PosSemidef) (hH1 : (1 - H).PosSemidef)
    (C γ : ℝ) (hC : 0 < C) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (h26 : ∀ W : Matrix κ κ ℂ, IsZeroDiagHerm W →
      SuperaddPerm.opNorm (H * opA U W * H) ≤ C * γ * hsNorm W) :
    (∀ ρ : Matrix ι ι ℂ, SuperaddPerm.IsDensity ρ →
      hsNorm (chanPhi U H ρ - (Fintype.card κ : ℂ)⁻¹ • (1 : Matrix κ κ ℂ)) ^ 2 ≤
        C ^ 2 * γ ^ 2 / (Fintype.card κ : ℝ) ^ 2) ∧
    Real.log (Fintype.card κ) - Real.log (1 + C ^ 2 * γ ^ 2 / (Fintype.card κ : ℝ)) ≤
      hmin (chanPhi U H) := by sorry

end ExplicitSuperadd
