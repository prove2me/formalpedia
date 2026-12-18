-- Prove2me | Theorems.hex_87.hex_c0.Thm_OneBitRenyi_lemma_4_1
-- name    : OneBitRenyi.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:48.963897+00:00
-- url     : https://prove2.me/theorems/87c08053-f6dc-5bdc-bf0b-3b2a43a869a7
-- title:
--   Lemma 4.1 — exact Gram radius $\Gamma_K(W)=\max\|G_x-I\|_{HS}=K\max\|\Phi(X)-I/K\|_{HS}$ and maximum purity $1/K+\Gamma_K^2/K^2$
-- statement:
--   For every finite unitary tuple $W=(W_1,\dots,W_K)$ in $U(m)$ and $\Phi(X)=\frac1K[\mathrm{Tr}(W_iXW_j^*)]_{ij}$,
--
--   $$
--   \Gamma_K(W)=\max_{\|x\|=1}\|G_x-I_K\|_{HS}=K\max_{X\in\mathcal D(\mathbb C^m)}\Big\|\Phi(X)-\frac{I_K}{K}\Big\|_{HS}\quad(20),\qquad
--   \max_{X\in\mathcal D(\mathbb C^m)}\mathrm{Tr}(\Phi(X)^2)=\frac1K+\frac{\Gamma_K(W)^2}{K^2}\quad(21).
--   $$
--
--   Each maximum is stated with attainment (`IsGreatest`).
--
--   Differences from the source:
--   - encoding: input dimension $m$ → `0 < m`; reason: the Bell vector (6) and $\mathcal D(\mathbb C^m)$ need $m\ge1$; excludes only the undefined case $m=0$
--   - encoding: a finite tuple $W_1,\dots,W_K$ → `0 < K`; reason: excludes only the empty tuple, for which $1/K$ is undefined; $K=1$ is kept (both sides of (20) are $0$, and (21) reads $1=1$)
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Lemma 4.1, p. 10

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_b9.hex_dd.Def_OneBitRenyi_Radius

open Matrix
open scoped ComplexOrder

namespace OneBitRenyi

/-- **Lemma 4.1** (exact Gram radius and maximum purity), arXiv:2609.18747v1, p. 10. For every
finite unitary tuple `W = (W_1, …, W_K)` in `U(m)` and the channel `Φ(X) = (1/K)[Tr(W_i X W_j*)]`,
`Γ_K(W) = max_{‖x‖=1} ‖G_x − I_K‖_HS = K max_{X ∈ D(C^m)} ‖Φ(X) − I_K/K‖_HS` (20) and
`max_{X ∈ D(C^m)} Tr(Φ(X)²) = 1/K + Γ_K(W)²/K²` (21). Each maximum is stated as `IsGreatest`
(value and attainment). -/
theorem lemma_4_1 {m K : ℕ} (hm : 0 < m) (hK : 0 < K) (W : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    IsGreatest {c : ℝ | ∃ x : Fin m → ℂ, star x ⬝ᵥ x = 1 ∧ c = hsNorm (gram W x - 1)}
      (GammaK W) ∧
    IsGreatest {c : ℝ | ∃ X : Matrix (Fin m) (Fin m) ℂ, IsDensity X ∧
      c = (K : ℝ) * hsNorm (phiW W X - ((K : ℂ)⁻¹) • (1 : Matrix (Fin K) (Fin K) ℂ))} (GammaK W) ∧
    IsGreatest {c : ℝ | ∃ X : Matrix (Fin m) (Fin m) ℂ, IsDensity X ∧
      c = (phiW W X * phiW W X).trace.re} (1 / (K : ℝ) + GammaK W ^ 2 / (K : ℝ) ^ 2) := by sorry

end OneBitRenyi
