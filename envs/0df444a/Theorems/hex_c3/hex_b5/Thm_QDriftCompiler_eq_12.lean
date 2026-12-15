-- Prove2me | Theorems.hex_c3.hex_b5.Thm_QDriftCompiler_eq_12
-- name    : QDriftCompiler.eq_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:19.823387+00:00
-- url     : https://prove2.me/theorems/c3b50540-1d79-5feb-a518-a82acac87b7f
-- title:
--   Eq. (12) — $\mathcal E^N$ is the average of the sampled circuits
-- statement:
--   Setting: $\mathbb C^d$ with $d\times d$ complex matrices as operators; $H=\sum_{j=1}^L h_jH_j$ with $L\ge1$, every $H_j$ Hermitian with $\|H_j\|\le1$ (operator norm), every $h_j>0$, $\lambda=\sum_jh_j$. Let $t\ge0$, $N\ge1$, $\tau=\lambda t/N$ and $\mathcal E(\rho)=\sum_j\frac{h_j}{\lambda}e^{i\tau H_j}\rho e^{-i\tau H_j}$. For every operator $\rho$ (in particular $|\psi\rangle\langle\psi|$)
--
--   $$\mathcal E^N(\rho)=\sum_{\mathbf j\in\{1,\dots,L\}^N}P_{\mathbf j}V_{\mathbf j}\rho V_{\mathbf j}^\dagger,\qquad P_{\mathbf j}=\lambda^{-N}\prod_{k=1}^Nh_{j_k},\quad V_{\mathbf j}=\prod_{k=1}^Ne^{i\tau H_{j_k}},$$
--
--   with the gate of $k=1$ applied first, and $\sum_{\mathbf j}P_{\mathbf j}=1$.
--
--   Differences from the source:
--   - generalization: every H_j normalised, ‖H_j‖ = 1 (p. 2) → opNorm (Hs j) ≤ 1; reason: the argument uses only ‖H_j‖ ≤ 1; normalised terms satisfy it, so the statement specializes to the source
--   - generalization: the pure input |ψ⟩⟨ψ| → every operator ρ; reason: the identity is linear in the input; |ψ⟩⟨ψ| is a special case
--   - reading: V_j = Π_{k=1}^N e^{iτH_{j_k}} with no stated order → the k = 1 gate applied first (matrix e^{iτH_{j_N}} ⋯ e^{iτH_{j_1}}); reason: the circuit is generated gate by gate in Fig. 1; the average over the product distribution does not depend on the order
--   - encoding: sequences j ∈ {1,…,L}^N → j : Fin N → Fin L; reason: relabelling; same instances
--   - generalization: t > 0 (App. B: 'all variables are positive real numbers') → 0 ≤ t; reason: the identity holds for every t; positive t is a special case
--   - reading: j selected from the product distribution P_j (p. 3) → also states Σ_j P_j = 1; reason: the source calls P_j a probability distribution on sequences; the clause makes that explicit
--   - generalization: system ℂ^d with d ≥ 1 (pp. 2, 5) → any d : ℕ (d = 0 allowed); reason: at d = 0 every operator space is zero and the statement holds trivially; every d ≥ 1 is a source instance, so it specializes to the source
-- source:
--   arXiv:1811.08017v2, Eq. (12) (p. 4)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, Eq. (12) (p. 4): the `N`-fold composition of the qDRIFT channel is the
average of the sampled circuits: for every operator `ρ` (in particular `|ψ⟩⟨ψ|`),
`E^N(ρ) = Σ_{j ∈ [L]^N} P_j V_j ρ V_j†` with `P_j = λ^{−N} Π_k h_{j_k}` and
`V_j = Π_k e^{iτH_{j_k}}`, `τ = λt/N`; and `Σ_j P_j = 1`. -/
theorem eq_12 {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : 1 ≤ N) (ρ : Op d) :
    (qdriftChannel h Hs (lam h * t / N) ^ N) ρ =
        ∑ j : Fin N → Fin L, ((seqProb h j : ℝ) : ℂ) •
          (circuit Hs (lam h * t / N) j * ρ * (circuit Hs (lam h * t / N) j)ᴴ) ∧
      ∑ j : Fin N → Fin L, seqProb h j = 1 := by sorry

end QDriftCompiler
