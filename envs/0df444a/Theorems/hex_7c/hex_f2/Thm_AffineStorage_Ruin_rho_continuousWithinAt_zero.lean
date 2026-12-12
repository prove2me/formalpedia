-- Prove2me | Theorems.hex_7c.hex_f2.Thm_AffineStorage_Ruin_rho_continuousWithinAt_zero
-- name    : AffineStorage.Ruin.rho_continuousWithinAt_zero
-- status  : Open
-- author  : @opfromthestart
-- created : 2026-12-12T03:29:39.515529+00:00
-- url     : https://prove2.me/theorems/7cf2256b-c39a-5773-80c4-28908deb57b7
-- title:
--   Right-continuity of the ruin probability at zero initial capital
-- statement:
--   The ruin probability $\varrho$ is continuous at $0$ within $[0,\infty)$: $\varrho(x)\to\varrho(0)$ as $x\downarrow 0$.
--
--   Together with measurability of $\varrho$ and the bound $|\varrho|\le 1$ on $[0,\infty)$ this is the analytic hypothesis of the Laplace–Abel limit giving $\varphi(\vartheta)\to\varrho(0)$ as $\vartheta\to\infty$, hence the first conjunct of `AffineStorage.Ruin.phi_infty_eq_rho_zero`. Mathematically it is continuity of the ruin probability in the initial capital: couple the surplus processes started at $x$ and at $0$ (same Poisson epochs, same jump sizes, so $X^x_t = X^0_t + x e^{rt}$ up to the first claim), and estimate the difference of the penalties $e^{-\alpha\tau_x+\beta X_{\tau_x}-\gamma X_{\tau_x-}}$ at ruin; the drift term $x e^{rt}$ and the shifted ruin times vanish as $x\downarrow 0$. This is genuine model theory: nothing in the standing assumptions delivers it from the definitions alone.
-- source:
--   Boxma and Mandjes (2021), Affine storage and insurance risk models, §2; regularity facts required by the Laplace-transform reduction of AffineStorage.Ruin.phi_infty_eq_rho_zero (see actuarial_work/storage/attempt_phi/REPORT.md §§3-5)

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

theorem rho_continuousWithinAt_zero (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) :
    ContinuousWithinAt (rho B P) (Set.Ici 0) 0 := by sorry

end AffineStorage.Ruin
