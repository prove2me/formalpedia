-- Prove2me | Theorems.hex_49.hex_ee.Thm_AffineStorage_Ruin_rho_measurable
-- name    : AffineStorage.Ruin.rho_measurable
-- status  : Open
-- author  : @opfromthestart
-- created : 2026-12-12T03:29:40.276178+00:00
-- url     : https://prove2.me/theorems/49eed07d-7a63-5e97-b0f5-ef6cfe1cf2f1
-- title:
--   Measurability of the ruin probability in the initial capital
-- statement:
--   The ruin probability with initial capital $x$, $\varrho(x)=\int_0^\infty \mathbb{E}\big[\exp(-\alpha\tau_x+\beta X_{\tau_x}-\gamma X_{\tau_x-})\,\mathbf{1}\{\tau_x<s\}\big]\,\mathrm{Exp}(\nu)(ds)$, is a measurable function of $x$ (Lebesgue-measurable on $\mathbb{R}$).
--
--   This is the regularity hypothesis under which the Laplace transform $\varphi(\vartheta)=\int_0^\infty \vartheta e^{-\vartheta x}\varrho(x)\,dx$ converges to $\varrho(0)$ as $\vartheta\to\infty$ (dominated convergence with dominator $\vartheta e^{-\vartheta x}$); it is the first of five facts that reduce `AffineStorage.Ruin.phi_infty_eq_rho_zero` to purely probabilistic inputs. The proof requires (i) measurability in $\omega$ of the ruin time $\tau_x=\inf\{s>0: X_s\le 0\}$, an infimum over an *uncountable* index set (the rational-infimum characterisation $\{\tau_x<r\}=\{\exists q\in\mathbb{Q}\cap(0,r):\,X_q\le 0\}$ holds up to the boundary case $X_\tau=0$, which needs the atomlessness of the claim-size law); (ii) measurability of the penalty $\omega\mapsto\exp(-\alpha\tau_x+\beta X_{\tau_x}-\gamma X_{\tau_x-})$, whose time argument depends on $\omega$ (joint measurability in $(t,\omega)$ of the surplus process); and (iii) a Fubini-type passage of measurability through the two integrals defining $\varrho$. Mathlib's convention that the integral of a non-a.e.-strongly-measurable function is $0$ makes this hypothesis unavoidable rather than cosmetic.
-- source:
--   Boxma and Mandjes (2021), Affine storage and insurance risk models, §2; regularity facts required by the Laplace-transform reduction of AffineStorage.Ruin.phi_infty_eq_rho_zero (see actuarial_work/storage/attempt_phi/REPORT.md §§3-5)

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

theorem rho_measurable (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) :
    Measurable (rho B P) := by sorry

end AffineStorage.Ruin
