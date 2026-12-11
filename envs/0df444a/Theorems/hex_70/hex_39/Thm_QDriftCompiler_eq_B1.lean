-- Prove2me | Theorems.hex_70.hex_39.Thm_QDriftCompiler_eq_B1
-- name    : QDriftCompiler.eq_B1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:50.08529+00:00
-- url     : https://prove2.me/theorems/703956df-f2e4-5165-91a7-ac49c2a4817a
-- title:
--   Eq. (B1) — $e^{iHt}\rho e^{-iHt}=e^{t\mathcal L}(\rho)=\sum_n t^n\mathcal L^n(\rho)/n!$
-- statement:
--   For every Hermitian $H\in\mathbb C^{d\times d}$, every real $t$ and every operator $\rho$, with $\mathcal L(\rho)=i(H\rho-\rho H)$, the series $\sum_{n\ge0}\frac{t^n}{n!}\mathcal L^n(\rho)$ converges and $e^{iHt}\rho e^{-iHt}=e^{t\mathcal L}(\rho)=\sum_{n=0}^\infty\frac{t^n\mathcal L^n(\rho)}{n!}$. In particular $e^{\tau\mathcal L_j}(\rho)=e^{i\tau H_j}\rho e^{-i\tau H_j}$.
--
--   Differences from the source:
--   - encoding: e^{tL}(ρ) = Σ_n tⁿLⁿ(ρ)/n! → HasSum (fun n => (tⁿ/n!) • Lⁿ ρ) (e^{itH} ρ e^{−itH}); reason: e^{tL} is the exponential series of the superoperator; HasSum states its convergence to the left side, the source's identity
--   - generalization: system ℂ^d with d ≥ 1 (pp. 2, 5) → any d : ℕ (d = 0 allowed); reason: at d = 0 every operator space is zero and the statement holds trivially; every d ≥ 1 is a source instance, so it specializes to the source
-- source:
--   arXiv:1811.08017v2, Eq. (B1) (p. 6)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, Eq. (B1) (p. 6): for every Hermitian `H`, real `t` and operator `ρ`,
`e^{iHt} ρ e^{−iHt} = e^{tL}(ρ) = Σ_{n≥0} tⁿ Lⁿ(ρ)/n!` with `L(ρ) = i(Hρ − ρH)`; the series
converges (`HasSum`) to the conjugated operator. -/
theorem eq_B1 {d : ℕ} (H : Op d) (hH : H.IsHermitian) (t : ℝ) (ρ : Op d) :
    HasSum (fun n : ℕ => (((t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) • ((liouvillian H ^ n) ρ))
      (expConj H t ρ) := by sorry

end QDriftCompiler
